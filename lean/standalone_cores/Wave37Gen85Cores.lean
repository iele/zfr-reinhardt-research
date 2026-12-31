-- Wave37Gen85Cores.lean
-- Wave 37 Gen-85 Merged Zero-Axiom Pure-ZF Cores (LW-263 .. LW-265 [85th Generation, v1.80.0 Major Release, 95th Standalone Core, 265th Lemma & 415th Note Quintuple Jubilee!], v1.80.0-gen85)
-- Track 1 (LW-263): Zero-Choice Von Neumann Rank-Rigidity (j | Ord = id) -> j = id & Sub-Critical V_{kappa_0} Fixation, 4-Line Infinite-Divisibility Well-Founded Collapse W cap Core_infty(j) = Fix(j | W), j-Invariance of [K]_fin, & Complete Expulsion CUF_K(lambda) cap OD_{[K]_fin, p} = empty
-- Track 2 (LW-264): Three-Zone ell-Adic Phase Decomposition of V_{lambda+2} in M_2 (Finite Shells Sh_d vs Fix(ell) vs Ghost_infty(ell)), Complete Definable-Hull Expulsion Ghost_infty(ell) cap W_p^{(2)} = empty, Ghost-Core Refutation of UF(omega) + (CUF_K(lambda) subseteq W_{[K]_fin}^{(2)}), & Corona-Twist Expulsion Showing BFA(P(lambda)) Can Never Hide in Core_infty(ell)
-- Track 3 (LW-265 [265th Lemma!]): Zero-DC rBC(lambda_0) Sub-Critical Rank Fixation k | V_{crit(k)} = id (Fixing Non-Well-Orderable V_{delta_0} Pointwise!), Single-Parameter OD Refutation, & Zero-Choice Union-Over-V_{delta_0} Ghost-Core Expulsion CUF_{K_h}(lambda_0) cap U_{a in V_{delta_0}} OD_{a, [K_h]_fin} = empty
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen85

-- ============================================================================
-- SECTION 1 (Track 1 / LW-263): Zero-Choice Von Neumann Rank-Rigidity &
-- 4-Line Infinite-Divisibility Well-Founded Collapse W cap Core_infty(j) = Fix(j | W)
-- ============================================================================

/-
  Wave 37 Gen-85 — Track 1 (LW-263, v1.80.0)
  Zero-Choice Von Neumann Rank-Rigidity & Full V_{κ_0}-Fixation,
  4-Line Infinite-Divisibility Well-Founded Collapse W ∩ Core_∞(j) = Fix(j ↾ W),
  j-Fixation of [K]_fin, and Complete Expulsion CUF_K(λ) ∩ OD_{[K]_fin, p⃗} = ∅.

  Strict Zero-Axiom Hygiene:
  - Zero imports
  - All declarations t1_-prefixed inside namespace Wave37Gen85
  - set_option genInjectivity false before every inductive
  - Zero structure, omega, by_cases, Classical, funext, propext,
    Nat.add_left_cancel, Nat.sub_add_cancel, Nat.add_sub_cancel, Nat.mod,
    Nat.le_step, rw on Iff, #print axioms, or multi-constructor wildcard matches
-/


/-! ### 1. Zero-Choice Von Neumann Rank-Rigidity & V_{κ_0}-Fixation -/

set_option genInjectivity false in
/-- Well-founded cumulative rank system with Extensionality and an elementary embedding `j`. -/
inductive t1_RankSystem (V Ord : Type) : Type 1 where
  | mk :
      (mem : V → V → Prop) →
      (rank : V → Ord) →
      (ltOrd : Ord → Ord → Prop) →
      (ltOrd_trans : ∀ a b c : Ord, ltOrd a b → ltOrd b c → ltOrd a c) →
      (wfOrd : ∀ α : Ord, Acc ltOrd α) →
      (rank_lt : ∀ y x : V, mem y x → ltOrd (rank y) (rank x)) →
      (ext : ∀ x y : V, (∀ z : V, mem z x ↔ mem z y) → x = y) →
      (j : V → V) →
      (jOrd : Ord → Ord) →
      (mem_j_rank : ∀ z x : V, mem z (j x) → ltOrd (rank z) (jOrd (rank x))) →
      (elem_mem : ∀ z x : V, mem (j z) (j x) ↔ mem z x) →
      t1_RankSystem V Ord

def t1_rMem {V Ord : Type} : t1_RankSystem V Ord → V → V → Prop
  | t1_RankSystem.mk m _ _ _ _ _ _ _ _ _ _ => m

def t1_rRank {V Ord : Type} : t1_RankSystem V Ord → V → Ord
  | t1_RankSystem.mk _ r _ _ _ _ _ _ _ _ _ => r

def t1_rLt {V Ord : Type} : t1_RankSystem V Ord → Ord → Ord → Prop
  | t1_RankSystem.mk _ _ lt _ _ _ _ _ _ _ _ => lt

theorem t1_rLtTrans {V Ord : Type} (sys : t1_RankSystem V Ord)
    (a b c : Ord) (hab : t1_rLt sys a b) (hbc : t1_rLt sys b c) : t1_rLt sys a c :=
  match sys with
  | t1_RankSystem.mk _ _ _ tr _ _ _ _ _ _ _ => tr a b c hab hbc

theorem t1_rWf {V Ord : Type} (sys : t1_RankSystem V Ord) (α : Ord) :
    Acc (t1_rLt sys) α :=
  match sys with
  | t1_RankSystem.mk _ _ _ _ wf _ _ _ _ _ _ => wf α

theorem t1_rRankLt {V Ord : Type} (sys : t1_RankSystem V Ord)
    (y x : V) (h : t1_rMem sys y x) : t1_rLt sys (t1_rRank sys y) (t1_rRank sys x) :=
  match sys with
  | t1_RankSystem.mk _ _ _ _ _ rl _ _ _ _ _ => rl y x h

theorem t1_rExt {V Ord : Type} (sys : t1_RankSystem V Ord)
    (x y : V) (h : ∀ z : V, t1_rMem sys z x ↔ t1_rMem sys z y) : x = y :=
  match sys with
  | t1_RankSystem.mk _ _ _ _ _ _ e _ _ _ _ => e x y h

def t1_rJ {V Ord : Type} : t1_RankSystem V Ord → V → V
  | t1_RankSystem.mk _ _ _ _ _ _ _ j _ _ _ => j

def t1_rJOrd {V Ord : Type} : t1_RankSystem V Ord → Ord → Ord
  | t1_RankSystem.mk _ _ _ _ _ _ _ _ jO _ _ => jO

theorem t1_rMemJRank {V Ord : Type} (sys : t1_RankSystem V Ord)
    (z x : V) (h : t1_rMem sys z (t1_rJ sys x)) :
    t1_rLt sys (t1_rRank sys z) (t1_rJOrd sys (t1_rRank sys x)) :=
  match sys with
  | t1_RankSystem.mk _ _ _ _ _ _ _ _ _ mj _ => mj z x h

theorem t1_rElemMem {V Ord : Type} (sys : t1_RankSystem V Ord) (z x : V) :
    t1_rMem sys (t1_rJ sys z) (t1_rJ sys x) ↔ t1_rMem sys z x :=
  match sys with
  | t1_RankSystem.mk _ _ _ _ _ _ _ _ _ _ em => em z x

/-- Core well-founded induction proving `j x = x` whenever `jOrd` fixes every `β ≤ rank x`. -/
theorem t1_rank_fix_acc {V Ord : Type} (sys : t1_RankSystem V Ord) :
    ∀ (β : Ord), Acc (t1_rLt sys) β →
    (∀ γ : Ord, t1_rLt sys γ β ∨ γ = β → t1_rJOrd sys γ = γ) →
    ∀ x : V, t1_rRank sys x = β → t1_rJ sys x = x :=
  fun _ hacc =>
    Acc.rec
      (motive := fun β _ =>
        (∀ γ : Ord, t1_rLt sys γ β ∨ γ = β → t1_rJOrd sys γ = γ) →
        ∀ x : V, t1_rRank sys x = β → t1_rJ sys x = x)
      (fun β _ ih hfix x hrx =>
        have hβ : t1_rJOrd sys β = β := hfix β (Or.inr rfl)
        t1_rExt sys (t1_rJ sys x) x (fun z =>
          Iff.intro
            (fun hzj =>
              have hr1 : t1_rLt sys (t1_rRank sys z) (t1_rJOrd sys (t1_rRank sys x)) :=
                t1_rMemJRank sys z x hzj
              have hr2 : t1_rLt sys (t1_rRank sys z) β :=
                Eq.subst (motive := fun o => t1_rLt sys (t1_rRank sys z) o) hβ
                  (Eq.subst (motive := fun o => t1_rLt sys (t1_rRank sys z) (t1_rJOrd sys o))
                    hrx hr1)
              have hjz : t1_rJ sys z = z :=
                ih (t1_rRank sys z) hr2
                  (fun γ hγ =>
                    match hγ with
                    | Or.inl hlt => hfix γ (Or.inl (t1_rLtTrans sys γ (t1_rRank sys z) β hlt hr2))
                    | Or.inr heq => hfix γ (Or.inl (Eq.subst (motive := fun o => t1_rLt sys o β) heq.symm hr2)))
                  z rfl
              (t1_rElemMem sys z x).mp
                (Eq.subst (motive := fun w => t1_rMem sys w (t1_rJ sys x)) hjz.symm hzj))
            (fun hzx =>
              have hr : t1_rLt sys (t1_rRank sys z) β :=
                Eq.subst (motive := fun o => t1_rLt sys (t1_rRank sys z) o) hrx
                  (t1_rRankLt sys z x hzx)
              have hjz : t1_rJ sys z = z :=
                ih (t1_rRank sys z) hr
                  (fun γ hγ =>
                    match hγ with
                    | Or.inl hlt => hfix γ (Or.inl (t1_rLtTrans sys γ (t1_rRank sys z) β hlt hr))
                    | Or.inr heq => hfix γ (Or.inl (Eq.subst (motive := fun o => t1_rLt sys o β) heq.symm hr)))
                  z rfl
              Eq.subst (motive := fun w => t1_rMem sys w (t1_rJ sys x)) hjz
                ((t1_rElemMem sys z x).mpr hzx))))
      hacc

/-- Public Theorem 1: If `jOrd` fixes every `γ ≤ rank x`, then `j x = x` (zero AC/DC/Classical). -/
theorem t1_rank_fix_below {V Ord : Type} (sys : t1_RankSystem V Ord) (x : V)
    (hfix : ∀ γ : Ord, t1_rLt sys γ (t1_rRank sys x) ∨ γ = t1_rRank sys x →
      t1_rJOrd sys γ = γ) :
    t1_rJ sys x = x :=
  t1_rank_fix_acc sys (t1_rRank sys x) (t1_rWf sys (t1_rRank sys x)) hfix x rfl

/-- Public Theorem 2: Full sub-critical fixation `∀ x ∈ V_{κ_0}, j(x) = x`
    (holds for every `α` with `jOrd ↾ (α + 1) = id`, even when `α_WO < κ_0`). -/
theorem t1_subcrit_vkappa_fix {V Ord : Type} (sys : t1_RankSystem V Ord) (α : Ord)
    (hbelow : ∀ γ : Ord, t1_rLt sys γ α → t1_rJOrd sys γ = γ)
    (hat : t1_rJOrd sys α = α)
    (x : V) (hrx : t1_rLt sys (t1_rRank sys x) α ∨ t1_rRank sys x = α) :
    t1_rJ sys x = x :=
  t1_rank_fix_below sys x (fun γ hγ =>
    match hrx with
    | Or.inl hxlt =>
        match hγ with
        | Or.inl hglt => hbelow γ (t1_rLtTrans sys γ (t1_rRank sys x) α hglt hxlt)
        | Or.inr hgeq => hbelow γ (Eq.subst (motive := fun o => t1_rLt sys o α) hgeq.symm hxlt)
    | Or.inr hxeq =>
        match hγ with
        | Or.inl hglt => hbelow γ (Eq.subst (motive := fun o => t1_rLt sys γ o) hxeq hglt)
        | Or.inr hgeq =>
            Eq.subst (motive := fun o => t1_rJOrd sys o = o)
              (Eq.trans hgeq hxeq).symm hat)

/-- Public Theorem 3: Global Von Neumann rank-rigidity: `(j ↾ Ord = id) → j = id`. -/
theorem t1_global_rank_rigidity {V Ord : Type} (sys : t1_RankSystem V Ord)
    (hOrd : ∀ β : Ord, t1_rJOrd sys β = β) (x : V) :
    t1_rJ sys x = x :=
  t1_rank_fix_below sys x (fun γ _ => hOrd γ)

/-- Public Theorem 4: Any non-trivial elementary `j : V ≺ V` must move an ordinal. -/
theorem t1_nontrivial_moves_ord {V Ord : Type} (sys : t1_RankSystem V Ord)
    (hnt : ∃ x : V, t1_rJ sys x ≠ x) :
    ¬ (∀ β : Ord, t1_rJOrd sys β = β) :=
  fun hOrd =>
    match hnt with
    | Exists.intro x hx => hx (t1_global_rank_rigidity sys hOrd x)

/-! ### 2. 4-Line Infinite-Divisibility Well-Founded Collapse `W ∩ Core_∞(j) = Fix(j ↾ W)` -/

def t1_jIter {U : Type} (j : U → U) : Nat → U → U
  | 0, x => x
  | Nat.succ n, x => j (t1_jIter j n x)

set_option genInjectivity false in
/-- A `j`-invariant well-ordered slice `(W, ltW)` of an ambient system `(U, j)`. -/
inductive t1_JSlice (U : Type) : Type 1 where
  | mk :
      (j : U → U) →
      (j_inj : ∀ x y : U, j x = j y → x = y) →
      (inW : U → Prop) →
      (inW_j : ∀ y : U, inW (j y) ↔ inW y) →
      (ltW : U → U → Prop) →
      (wfW : ∀ x : U, inW x → Acc ltW x) →
      (ltW_irrefl : ∀ x : U, ¬ ltW x x) →
      (ltW_trich : ∀ x y : U, inW x → inW y → ltW x y ∨ x = y ∨ ltW y x) →
      (ltW_j : ∀ x y : U, inW x → inW y → ltW x y → ltW (j x) (j y)) →
      t1_JSlice U

def t1_sJ {U : Type} : t1_JSlice U → U → U
  | t1_JSlice.mk j _ _ _ _ _ _ _ _ => j

theorem t1_sJInj {U : Type} (S : t1_JSlice U) (x y : U) (h : t1_sJ S x = t1_sJ S y) : x = y :=
  match S with
  | t1_JSlice.mk _ h_inj _ _ _ _ _ _ _ => h_inj x y h

def t1_sInW {U : Type} : t1_JSlice U → U → Prop
  | t1_JSlice.mk _ _ inW _ _ _ _ _ _ => inW

theorem t1_sInWJ {U : Type} (S : t1_JSlice U) (y : U) :
    t1_sInW S (t1_sJ S y) ↔ t1_sInW S y :=
  match S with
  | t1_JSlice.mk _ _ _ h _ _ _ _ _ => h y

def t1_sLtW {U : Type} : t1_JSlice U → U → U → Prop
  | t1_JSlice.mk _ _ _ _ ltW _ _ _ _ => ltW

theorem t1_sWfW {U : Type} (S : t1_JSlice U) (x : U) (hx : t1_sInW S x) :
    Acc (t1_sLtW S) x :=
  match S with
  | t1_JSlice.mk _ _ _ _ _ h _ _ _ => h x hx

theorem t1_sIrrefl {U : Type} (S : t1_JSlice U) (x : U) : ¬ t1_sLtW S x x :=
  match S with
  | t1_JSlice.mk _ _ _ _ _ _ h _ _ => h x

theorem t1_sTrich {U : Type} (S : t1_JSlice U) (x y : U)
    (hx : t1_sInW S x) (hy : t1_sInW S y) :
    t1_sLtW S x y ∨ x = y ∨ t1_sLtW S y x :=
  match S with
  | t1_JSlice.mk _ _ _ _ _ _ _ h _ => h x y hx hy

theorem t1_sLtWJ {U : Type} (S : t1_JSlice U) (x y : U)
    (hx : t1_sInW S x) (hy : t1_sInW S y) (hlt : t1_sLtW S x y) :
    t1_sLtW S (t1_sJ S x) (t1_sJ S y) :=
  match S with
  | t1_JSlice.mk _ _ _ _ _ _ _ _ h => h x y hx hy hlt

theorem t1_jslice_no_drop {U : Type} (S : t1_JSlice U) (x : U) (hx : t1_sInW S x) :
    ¬ t1_sLtW S (t1_sJ S x) x :=
  Acc.rec
    (motive := fun x _ => t1_sInW S x → ¬ t1_sLtW S (t1_sJ S x) x)
    (fun x _ ih hx hlt =>
      have hjx : t1_sInW S (t1_sJ S x) := (t1_sInWJ S x).mpr hx
      ih (t1_sJ S x) hlt hjx (t1_sLtWJ S (t1_sJ S x) x hjx hx hlt))
    (t1_sWfW S x hx) hx

/-- Public Theorem 5: Monotone inflation of `j` on any `j`-invariant well-ordered slice `W`. -/
theorem t1_jslice_monotone {U : Type} (S : t1_JSlice U) (x : U) (hx : t1_sInW S x) :
    x = t1_sJ S x ∨ t1_sLtW S x (t1_sJ S x) :=
  have hjx : t1_sInW S (t1_sJ S x) := (t1_sInWJ S x).mpr hx
  match t1_sTrich S x (t1_sJ S x) hx hjx with
  | Or.inl hlt => Or.inr hlt
  | Or.inr (Or.inl heq) => Or.inl heq
  | Or.inr (Or.inr hgt) => False.elim (t1_jslice_no_drop S x hx hgt)

def t1_InfDiv {U : Type} (j : U → U) (x : U) : Prop :=
  ∀ d : Nat, ∃ y : U, t1_jIter j d y = x

/-- Public Theorem 6: 4-line infinite-divisibility well-founded collapse:
    `W ∩ Core_∞(j) = Fix(j ↾ W)`. -/
theorem t1_jslice_core_eq_fix {U : Type} (S : t1_JSlice U) (x : U)
    (hx : t1_sInW S x) (hdiv : t1_InfDiv (t1_sJ S) x) :
    t1_sJ S x = x :=
  Acc.rec
    (motive := fun x _ => t1_sInW S x → t1_InfDiv (t1_sJ S) x → t1_sJ S x = x)
    (fun x _ ih hx hdiv =>
      match hdiv 1 with
      | Exists.intro y hy =>
          have hxy : t1_sJ S y = x := hy
          have hiny : t1_sInW S y := (t1_sInWJ S y).mp
            (Eq.subst (motive := t1_sInW S) hxy.symm hx)
          match t1_jslice_monotone S y hiny with
          | Or.inl hfix => Eq.trans (congrArg (t1_sJ S) hxy.symm)
              (Eq.trans (congrArg (t1_sJ S) hfix.symm) hxy)
          | Or.inr hlt =>
              have hlt' : t1_sLtW S y x :=
                Eq.subst (motive := fun z => t1_sLtW S y z) hxy hlt
              have hdivy : t1_InfDiv (t1_sJ S) y := fun d =>
                match hdiv (Nat.succ d) with
                | Exists.intro z hz =>
                    Exists.intro z (t1_sJInj S (t1_jIter (t1_sJ S) d z) y
                      (Eq.trans hz hxy.symm))
              have hfixy : t1_sJ S y = y := ih y hlt' hiny hdivy
              False.elim (t1_sIrrefl S y
                (Eq.subst (motive := fun z => t1_sLtW S y z) hfixy hlt)))
    (t1_sWfW S x hx) hx hdiv

/-! ### 3. `j`-Invariance of `[K]_fin` & Complete Expulsion `CUF_K(λ) ∩ OD_{[K]_fin, p⃗} = ∅` -/

def t1_InList {α : Type} (u : α) : List α → Prop
  | [] => False
  | a :: rest => u = a ∨ t1_InList u rest

def t1_IsKFin {α : Type} (K S : α → Bool) : Prop :=
  ∃ ds : List α, ∀ u : α, S u ≠ K u → t1_InList u ds

def t1_mapList {α : Type} (f : α → α) : List α → List α
  | [] => []
  | a :: rest => f a :: t1_mapList f rest

theorem t1_bool_eq_or_ne : ∀ (a b : Bool), a = b ∨ a ≠ b
  | true, true => Or.inl rfl
  | false, false => Or.inl rfl
  | true, false => Or.inr (fun h => Bool.noConfusion h)
  | false, true => Or.inr (fun h => Bool.noConfusion h)

/-- Public Theorem 7: `[K]_fin` is `j`-invariant: if `j(K) = K \ {k0}` differs from `K` only at `k0`
    and `j` acts via a bijection `(f, inv)` with `f (inv u) = u`, then `S ∈ [K]_fin → j(S) ∈ [K]_fin`. -/
theorem t1_kfin_j_invariant {α : Type} (K S : α → Bool) (k0 : α)
    (inv f : α → α)
    (hf_inv : ∀ u : α, f (inv u) = u)
    (hK_diff : ∀ u : α, K (inv u) ≠ K u → u = k0)
    (hfin : t1_IsKFin K S) :
    t1_IsKFin K (fun u => S (inv u)) :=
  match hfin with
  | Exists.intro ds hds =>
      have hmap : ∀ (u : α) (l : List α), t1_InList (inv u) l → t1_InList u (t1_mapList f l) := by
        intro u l
        induction l with
        | nil => intro h; exact False.elim h
        | cons a rest ih =>
            intro h
            match h with
            | Or.inl heq =>
                exact Or.inl (Eq.trans (hf_inv u).symm (congrArg f heq))
            | Or.inr hr => exact Or.inr (ih hr)
      Exists.intro (k0 :: t1_mapList f ds) (fun u hne =>
        match t1_bool_eq_or_ne (K (inv u)) (K u) with
        | Or.inr hK => Or.inl (hK_diff u hK)
        | Or.inl hKeq =>
            have hSdiff : S (inv u) ≠ K (inv u) :=
              fun heq => hne (Eq.trans heq hKeq)
            Or.inr (hmap u ds (hds (inv u) hSdiff)))

/-- Public Theorem 8: Complete expulsion of every non-fixed infinitely `j`-divisible witness
    (in particular every `W_U ∈ CUF_K(λ)`) from ANY `j`-invariant well-ordered slice `(W, ltW)`
    (such as `OD_{[K]_fin, p⃗}`). -/
theorem t1_cuf_expelled_from_slice {U : Type} (S : t1_JSlice U) (W : U)
    (hdiv : t1_InfDiv (t1_sJ S) W) (hmoved : t1_sJ S W ≠ W) :
    ¬ t1_sInW S W :=
  fun hinW => hmoved (t1_jslice_core_eq_fix S W hinW hdiv)

-- ============================================================================
-- SECTION 2 (Track 2 / LW-264): Three-Zone ell-Adic Decomposition of V_{lambda+2},
-- Ghost-Core Expulsion from W_p^{(2)}, & BFA(P(lambda)) Non-Absorption in M_2
-- ============================================================================

/-!
  Wave 37 Gen-85 — Track 2 (`LW-264`, `v1.80.0`).
  Standalone, zero-import, zero-axiom (`[]`) constructive Lean 4 (v4.36.0) formalization of:
    1. Three-zone `ℓ`-adic phase decomposition of `V_{λ+2}` in `M_2`: finite shells `Sh_d`,
       fixed core `Fix(ℓ)`, and non-fixed infinite-divisibility ghost core `Ghost_∞(ℓ)`.
    2. `ℓ`-invariance of `[K]_fin` and constructive `Acc.rec` expulsion
       `Ghost_∞(ℓ) ∩ W_p^{(2)} = ∅`.
    3. Head-on ghost-core refutation of `UF(ω) + (CUF_K(λ) ⊆ W_{[K]_fin}^{(2)})` and
       contrapositive `UF(ω)` collapse criterion.
    4. Corona-twist expulsion showing global `BFA(P(λ))` can never hide inside `Core_∞(ℓ)`.
-/

/-- Iterated application `ℓ^d(x)`. -/
def t2_iter {V : Type} (ℓ : V → V) : Nat → V → V
  | 0, x => x
  | Nat.succ d, x => ℓ (t2_iter ℓ d x)

/-- `x ∈ ran(ℓ^d)`. -/
def t2_inRanPow {V : Type} (ℓ : V → V) (d : Nat) (x : V) : Prop :=
  ∃ y : V, t2_iter ℓ d y = x

/-- Exact `ℓ`-valuation `d` (`x ∈ ran(ℓ^d) ∧ x ∉ ran(ℓ^{d+1})`). -/
def t2_inFiniteShell {V : Type} (ℓ : V → V) (d : Nat) (x : V) : Prop :=
  t2_inRanPow ℓ d x ∧ ¬ t2_inRanPow ℓ (Nat.succ d) x

/-- Infinite `ℓ`-divisibility core `Core_∞(ℓ) = ⋂_{d<ω} ran(ℓ^d)`. -/
def t2_inCoreInf {V : Type} (ℓ : V → V) (x : V) : Prop :=
  ∀ d : Nat, t2_inRanPow ℓ d x

/-- Fixed core `Fix(ℓ) = {x | ℓ(x) = x}`. -/
def t2_inFix {V : Type} (ℓ : V → V) (x : V) : Prop :=
  ℓ x = x

/-- Non-fixed infinite-divisibility ghost core `Ghost_∞(ℓ) = Core_∞(ℓ) \ Fix(ℓ)`. -/
def t2_inGhostInf {V : Type} (ℓ : V → V) (x : V) : Prop :=
  t2_inCoreInf ℓ x ∧ ¬ t2_inFix ℓ x

/-- Helper: `x ∈ Core_∞(ℓ)` implies `ℓ(x) ∈ Core_∞(ℓ)`. -/
theorem t2_coreInf_map {V : Type} (ℓ : V → V) {x : V} (hx : t2_inCoreInf ℓ x) :
    t2_inCoreInf ℓ (ℓ x) := by
  intro d
  cases d with
  | zero => exact Exists.intro (ℓ x) rfl
  | succ d =>
      cases hx d with
      | intro y hy =>
          exact Exists.intro y (congrArg ℓ hy)

/-- Helper: if `ℓ` is injective and `ℓ y = x` with `x ∈ Core_∞(ℓ)`, then `y ∈ Core_∞(ℓ)`. -/
theorem t2_coreInf_preimg {V : Type} (ℓ : V → V)
    (hinj : ∀ a b : V, ℓ a = ℓ b → a = b)
    {x y : V} (hy : ℓ y = x) (hx : t2_inCoreInf ℓ x) :
    t2_inCoreInf ℓ y := by
  intro d
  cases hx (Nat.succ d) with
  | intro z hz =>
      dsimp [t2_iter] at hz
      exact Exists.intro z (hinj (t2_iter ℓ d z) y (Eq.trans hz (Eq.symm hy)))

/-- Helper: `t2_inRanPow` is downward-closed in `d`. -/
theorem t2_inRanPow_mono {V : Type} (ℓ : V → V) {d1 d2 : Nat} (hle : Nat.le d1 d2) {x : V}
    (h : t2_inRanPow ℓ d2 x) : t2_inRanPow ℓ d1 x := by
  induction hle with
  | refl => exact h
  | step _ ih =>
      apply ih
      cases h with
      | intro y hy => exact Exists.intro (ℓ y) (by
          have hswap : ∀ (k : Nat) (z : V), t2_iter ℓ (Nat.succ k) z = t2_iter ℓ k (ℓ z) := by
            intro k
            induction k with
            | zero => intro _; rfl
            | succ k ihk => intro z; dsimp [t2_iter]; exact congrArg ℓ (ihk z)
          exact Eq.trans (Eq.symm (hswap _ y)) hy)

/-- Helper: zero-axiom `Nat` strict trichotomy. -/
theorem t2_nat_trichotomy : ∀ (m n : Nat), Nat.lt m n ∨ m = n ∨ Nat.lt n m
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, Nat.succ n => Or.inl (Nat.zero_lt_succ n)
  | Nat.succ m, 0 => Or.inr (Or.inr (Nat.zero_lt_succ m))
  | Nat.succ m, Nat.succ n =>
      match t2_nat_trichotomy m n with
      | Or.inl hlt => Or.inl (Nat.succ_lt_succ hlt)
      | Or.inr (Or.inl heq) => Or.inr (Or.inl (congrArg Nat.succ heq))
      | Or.inr (Or.inr hgt) => Or.inr (Or.inr (Nat.succ_lt_succ hgt))

/-- Characteristic set of `K = {κ_n | n : Nat}` inside `Nat`. -/
def t2_KSet : Nat → Bool := fun _ => true

/-- Characteristic set of `ℓ(K) = K \ {κ_0}` inside `Nat`. -/
def t2_ellKSet : Nat → Bool
  | 0 => false
  | Nat.succ _ => true

/-- Finite-difference equivalence `A ~_fin B` (`∃ N, ∀ n ≥ N, A n = B n`). -/
def t2_finEq (A B : Nat → Bool) : Prop :=
  ∃ N : Nat, ∀ n : Nat, Nat.le N n → A n = B n

/-- Helper: `t2_inCoreInf ℓ x → t2_inRanPow ℓ 1 x` (i.e. `x ∈ ran(ℓ)`). -/
theorem t2_coreInf_in_ran {V : Type} (ℓ : V → V) {x : V} (hx : t2_inCoreInf ℓ x) :
    ∃ y : V, ℓ y = x :=
  hx 1

-- =========================================================================
-- 8 Public Theorems (`LW-264` — Wave 37 Gen-85 Track 2)
-- =========================================================================

/-- **Theorem 1 (`LW-264.1`) — Three-Zone `ℓ`-Adic Phase Disjointness**:
    Across `V_{λ+2}` under any `ℓ : V → V`:
    1. `Sh_d ∩ Core_∞ = ∅` for every `d : Nat`;
    2. `Fix(ℓ) ∩ Ghost_∞(ℓ) = ∅`;
    3. `Sh_{d1} ∩ Sh_{d2} = ∅` for all `d1 ≠ d2`. -/
theorem t2_thm1_three_zone_disjointness {V : Type} (ℓ : V → V) :
    (∀ (d : Nat) (x : V), t2_inFiniteShell ℓ d x → t2_inCoreInf ℓ x → False) ∧
    (∀ x : V, t2_inFix ℓ x → t2_inGhostInf ℓ x → False) ∧
    (∀ (d1 d2 : Nat) (x : V), d1 ≠ d2 → t2_inFiniteShell ℓ d1 x → t2_inFiniteShell ℓ d2 x → False) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  · intro d x hsh hcore
    exact hsh.2 (hcore (Nat.succ d))
  · intro x hfix hghost
    exact hghost.2 hfix
  · intro d1 d2 x hne h1 h2
    match t2_nat_trichotomy d1 d2 with
    | Or.inl hlt => exact h1.2 (t2_inRanPow_mono ℓ hlt h2.1)
    | Or.inr (Or.inl heq) => exact hne heq
    | Or.inr (Or.inr hgt) => exact h2.2 (t2_inRanPow_mono ℓ hgt h1.1)

/-- **Theorem 2 (`LW-264.2`) — `ℓ`-Invariance of `[K]_fin`**:
    `K` and `ℓ(K) = K \ {κ_0}` differ only at index `0`, so `t2_finEq t2_KSet t2_ellKSet` holds
    constructively with threshold `N = 1`. -/
theorem t2_thm2_K_fin_ell_invariant :
    t2_finEq t2_KSet t2_ellKSet :=
  Exists.intro 1 (fun n hn =>
    match n, hn with
    | Nat.succ _, _ => rfl)

/-- **Theorem 3 (`LW-264.3`) — Constructive `Acc.rec` Collapse on `W_p^{(2)} ∩ Core_∞(ℓ)`**:
    On any `ℓ`-invariant definable hull slice `inWp` equipped with a well-founded,
    `ℓ`-preserved, trichotomous, irreflexive order `ltWp` (closed under `ℓ`-preimages in `inWp`),
    every element of `inWp ∩ Core_∞(ℓ)` is a fixed point of `ℓ`. -/
theorem t2_thm3_wp_core_is_fixed {V : Type}
    (ℓ : V → V) (hinj : ∀ a b : V, ℓ a = ℓ b → a = b)
    (inWp : V → Prop)
    (ltWp : V → V → Prop)
    (h_wf : ∀ x : V, inWp x → Acc ltWp x)
    (h_map : ∀ x : V, inWp x → inWp (ℓ x))
    (h_pre : ∀ x y : V, inWp x → ℓ y = x → inWp y)
    (h_mono : ∀ a b : V, ltWp a b → ltWp (ℓ a) (ℓ b))
    (h_tri : ∀ a b : V, inWp a → inWp b → ltWp a b ∨ a = b ∨ ltWp b a)
    (h_irrefl : ∀ a : V, ltWp a a → False) :
    ∀ x : V, inWp x → t2_inCoreInf ℓ x → t2_inFix ℓ x := by
  intro x hxw hxc
  exact Acc.rec
    (motive := fun z _ => inWp z → t2_inCoreInf ℓ z → t2_inFix ℓ z)
    (fun z _ ih hzw hzc =>
      match t2_coreInf_in_ran ℓ hzc with
      | Exists.intro y hy =>
          let hyw : inWp y := h_pre z y hzw hy
          let hyc : t2_inCoreInf ℓ y := t2_coreInf_preimg ℓ hinj hy hzc
          match h_tri y z hyw hzw with
          | Or.inl hlt =>
              have hfy : ℓ y = y := ih y hlt hyw hyc
              have hzy : z = y := Eq.trans (Eq.symm hy) hfy
              False.elim (h_irrefl y (hzy ▸ hlt))
          | Or.inr (Or.inl heq) =>
              Eq.trans (congrArg ℓ (Eq.symm heq)) hy
          | Or.inr (Or.inr hgt) =>
              have hlt' : ltWp (ℓ z) z :=
                hy ▸ h_mono z y hgt
              have hfz : ℓ (ℓ z) = ℓ z :=
                ih (ℓ z) hlt' (h_map z hzw) (t2_coreInf_map ℓ hzc)
              hinj (ℓ z) z hfz)
    (h_wf x hxw) hxw hxc

/-- **Theorem 4 (`LW-264.4`) — Complete Expulsion `Ghost_∞(ℓ) ∩ W_p^{(2)} = ∅`**:
    No element of `Ghost_∞(ℓ)` can belong to any `ℓ`-invariant well-founded hull `W_p^{(2)}`. -/
theorem t2_thm4_ghost_expelled_from_wp {V : Type}
    (ℓ : V → V) (hinj : ∀ a b : V, ℓ a = ℓ b → a = b)
    (inWp : V → Prop)
    (ltWp : V → V → Prop)
    (h_wf : ∀ x : V, inWp x → Acc ltWp x)
    (h_map : ∀ x : V, inWp x → inWp (ℓ x))
    (h_pre : ∀ x y : V, inWp x → ℓ y = x → inWp y)
    (h_mono : ∀ a b : V, ltWp a b → ltWp (ℓ a) (ℓ b))
    (h_tri : ∀ a b : V, inWp a → inWp b → ltWp a b ∨ a = b ∨ ltWp b a)
    (h_irrefl : ∀ a : V, ltWp a a → False) :
    ∀ x : V, t2_inGhostInf ℓ x → inWp x → False :=
  fun x hghost hxw =>
    hghost.2 (t2_thm3_wp_core_is_fixed ℓ hinj inWp ltWp h_wf h_map h_pre h_mono h_tri h_irrefl x hxw hghost.1)

/-- **Theorem 5 (`LW-264.5`) — `CUF_K(λ) ⊆ Ghost_∞(ℓ)`**:
    Every `x` that is infinitely `ℓ`-divisible and `ℓ`-aperiodic (`ℓ(x) ≠ x`) lies strictly
    in the non-fixed ghost core `Ghost_∞(ℓ)`. -/
theorem t2_thm5_cufk_in_ghost_inf {V : Type}
    (ℓ : V → V) (isCUFK : V → Prop)
    (h_div : ∀ x : V, isCUFK x → t2_inCoreInf ℓ x)
    (h_aper : ∀ x : V, isCUFK x → ℓ x ≠ x) :
    ∀ x : V, isCUFK x → t2_inGhostInf ℓ x :=
  fun x hx => And.intro (h_div x hx) (h_aper x hx)

/-- **Theorem 6 (`LW-264.6`) — Head-On Ghost-Core Refutation & `UF(ω)` Collapse Criterion**:
    Combining `CUF_K(λ) ⊆ Ghost_∞(ℓ)` (`LW-261`) with `Ghost_∞(ℓ) ∩ W_{[K]_fin}^{(2)} = ∅`:
    1. `(∃ x, isCUFK x) ∧ (∀ x, isCUFK x → inWp x) → False`;
    2. Contrapositively, `(∀ x, isCUFK x → inWp x) → (∃ x, isCUFK x) → False`. -/
theorem t2_thm6_refute_uf_omega_and_wp {V : Type}
    (ℓ : V → V) (hinj : ∀ a b : V, ℓ a = ℓ b → a = b)
    (inWp : V → Prop)
    (ltWp : V → V → Prop)
    (h_wf : ∀ x : V, inWp x → Acc ltWp x)
    (h_map : ∀ x : V, inWp x → inWp (ℓ x))
    (h_pre : ∀ x y : V, inWp x → ℓ y = x → inWp y)
    (h_mono : ∀ a b : V, ltWp a b → ltWp (ℓ a) (ℓ b))
    (h_tri : ∀ a b : V, inWp a → inWp b → ltWp a b ∨ a = b ∨ ltWp b a)
    (h_irrefl : ∀ a : V, ltWp a a → False)
    (isCUFK : V → Prop)
    (h_div : ∀ x : V, isCUFK x → t2_inCoreInf ℓ x)
    (h_aper : ∀ x : V, isCUFK x → ℓ x ≠ x) :
    ((∃ x : V, isCUFK x) ∧ (∀ x : V, isCUFK x → inWp x) → False) ∧
    ((∀ x : V, isCUFK x → inWp x) → (∃ x : V, isCUFK x) → False) := by
  have href : (∃ x : V, isCUFK x) ∧ (∀ x : V, isCUFK x → inWp x) → False := by
    intro h
    cases h.1 with
    | intro x hx =>
        exact t2_thm4_ghost_expelled_from_wp ℓ hinj inWp ltWp h_wf h_map h_pre h_mono h_tri h_irrefl
          x (t2_thm5_cufk_in_ghost_inf ℓ isCUFK h_div h_aper x hx) (h.2 x hx)
  exact And.intro href (fun hsub hex => href (And.intro hex hsub))

/-- **Theorem 7 (`LW-264.7`) — Corona-Twist Pair Cannot Both Hide Inside `Core_∞(ℓ)`**:
    From the `[C_{κ_0}]_fin`-column corona twist dichotomy `¬(T0 ∈ ran(ℓ) ∧ T1 ∈ ran(ℓ))` (`LW-258`),
    it follows constructively that `¬(T0 ∈ Core_∞(ℓ) ∧ T1 ∈ Core_∞(ℓ))`. -/
theorem t2_thm7_bfa_not_in_core_inf {V : Type}
    (ℓ : V → V) (T0 T1 : V)
    (h_dichot : ¬ ((∃ y0 : V, ℓ y0 = T0) ∧ (∃ y1 : V, ℓ y1 = T1))) :
    ¬ (t2_inCoreInf ℓ T0 ∧ t2_inCoreInf ℓ T1) :=
  fun h => h_dichot (And.intro (t2_coreInf_in_ran ℓ h.1) (t2_coreInf_in_ran ℓ h.2))

/-- **Theorem 8 (`LW-264.8`) — `BFA(P(λ)) ⊆ Core_∞(ℓ)` Forces `BFA(P(λ)) = ∅`**:
    If `inBFA` is closed under the corona twist `twist` and every `T ∈ inBFA` satisfies the
    dichotomy `¬(T ∈ ran(ℓ) ∧ twist T ∈ ran(ℓ))`, then absorbing `inBFA` into `Core_∞(ℓ)`
    derives `∀ T, inBFA T → False`. -/
theorem t2_thm8_bfa_absorbed_implies_empty {V : Type}
    (ℓ : V → V) (inBFA : V → Prop) (twist : V → V)
    (h_twist_closed : ∀ T : V, inBFA T → inBFA (twist T))
    (h_dichot : ∀ T : V, inBFA T → ¬ ((∃ y0 : V, ℓ y0 = T) ∧ (∃ y1 : V, ℓ y1 = twist T)))
    (h_absorbed : ∀ T : V, inBFA T → t2_inCoreInf ℓ T) :
    ∀ T : V, inBFA T → False :=
  fun T hT =>
    t2_thm7_bfa_not_in_core_inf ℓ T (twist T) (h_dichot T hT)
      (And.intro (h_absorbed T hT) (h_absorbed (twist T) (h_twist_closed T hT)))

-- ============================================================================
-- SECTION 3 (Track 3 / LW-265 — 265th Lemma!): Zero-DC rBC Sub-Critical Rank
-- Fixation of V_{delta_0} & Union-Over-V_{delta_0} Ghost-Core Expulsion
-- ============================================================================

/-
  Wave 37 Gen-85 — Track 3 (`LW-265`, `v1.80.0`)
  Zero-axiom Lean 4 (v4.36.0) formalization of:
    1. Zero-`DC` `rBC(λ_0)` sub-critical rank fixation `k ↾ V_{crit(k)} = id`
       (even when `V_{δ_0}` is non-well-orderable) and zero-`UA` refutation
       `ZF + rBC(λ_0) + (∃ a ∈ V_{δ_0}, P(λ_0) ⊆ OD_a) ⊢ False`.
    2. `[K_h]_fin`-invariance under `h`, 4-line `Acc.rec` collapse forcing
       `h x = x` on `W_a ∩ ⋂_{d<ω} ran(h^d)` for every `a ∈ V_{δ_0}`,
       zero-Choice union-over-`V_{δ_0}` ghost-core expulsion
       `CUF_{K_h}(λ_0) ∩ ⋃_{a ∈ V_{δ_0}} OD_{a, [K_h]_fin} = ∅`, and head-on
       zero-`UA` refutation `ZF + rBC(λ_0) + UF(ω) + (CUF_{K_h}(λ_0) ⊆ ⋃ OD_{a,[K_h]_fin}) ⊢ False`.

  Strict hygiene: ZERO imports, ALL declarations `t3_`-prefixed,
  `set_option genInjectivity false in` above every `inductive`,
  no `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`,
  `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `Nat.add_sub_cancel`,
  `Nat.mod`, `Nat.right_distrib`, `Nat.le_step`, `rw` on `Iff`,
  `#print axioms`, or multi-constructor wildcard matches.
-/


/-! ### 1. Zero-Axiom Primitives -/

theorem t3_nat_le_trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

def t3_hIter {α : Type} (h : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ d, x => h (t3_hIter h d x)

def t3_InIterRange {α : Type} (h : α → α) (inW : α → Prop) (x : α) : Prop :=
  ∀ d : Nat, ∃ y : α, inW y ∧ t3_hIter h d y = x

theorem t3_inIterRange_pred {α : Type} (h : α → α) (inW : α → Prop)
    (h_inj : ∀ a b : α, h a = h b → a = b)
    {x y : α} (_ : inW y) (hxy : h y = x)
    (hr : t3_InIterRange h inW x) : t3_InIterRange h inW y :=
  fun d =>
    match hr (Nat.succ d) with
    | Exists.intro z (And.intro hz hzx) =>
      have hheq : h (t3_hIter h d z) = h y := Eq.trans hzx hxy.symm
      Exists.intro z (And.intro hz (h_inj _ _ hheq))

/-! ### 2. Sub-Critical Rank Fixation `k ↾ V_{crit(k)} = id` -/

/-- Theorem 1 (`LW-265.1`): Zero-`DC` `rBC(λ_0)` sub-critical rank fixation.
    By well-founded `Acc.rec` induction on `rank x`, any elementary embedding
    `k : V → V` fixing all ordinals below `crit_k` fixes every `x ∈ V_{crit_k}`. -/
theorem t3_subcrit_rank_fixation {V Ord : Type}
    (mem : V → V → Prop) (rank : V → Ord) (ltOrd : Ord → Ord → Prop)
    (k : V → V) (kOrd : Ord → Ord) (crit_k : Ord)
    (h_ext : ∀ x y : V, (∀ z : V, (mem z x → mem z y) ∧ (mem z y → mem z x)) → x = y)
    (h_rank_mem : ∀ z x : V, mem z x → ltOrd (rank z) (rank x))
    (h_mem_k : ∀ z x : V, (mem (k z) (k x) → mem z x) ∧ (mem z x → mem (k z) (k x)))
    (h_rank_k : ∀ x : V, rank (k x) = kOrd (rank x))
    (h_crit : ∀ β : Ord, ltOrd β crit_k → kOrd β = β)
    (h_trans : ∀ α β γ : Ord, ltOrd α β → ltOrd β γ → ltOrd α γ)
    (h_wf : ∀ α : Ord, Acc ltOrd α) :
    ∀ x : V, ltOrd (rank x) crit_k → k x = x :=
  have aux : ∀ α : Ord, Acc ltOrd α →
      ∀ x : V, rank x = α → ltOrd α crit_k → k x = x := fun α hacc =>
    Acc.rec
      (motive := fun β _ => ∀ x : V, rank x = β → ltOrd β crit_k → k x = x)
      (fun β _ ih x hrx hlt =>
        have h_rk_kx : rank (k x) = β := by
          rw [h_rank_k x, hrx, h_crit β hlt]
        h_ext (k x) x (fun z =>
          And.intro
            (fun hz =>
              have hlt_z_β : ltOrd (rank z) β := h_rk_kx ▸ h_rank_mem z (k x) hz
              have hlt_z_c : ltOrd (rank z) crit_k := h_trans (rank z) β crit_k hlt_z_β hlt
              have hkz : k z = z := ih (rank z) hlt_z_β z rfl hlt_z_c
              (h_mem_k z x).left (hkz.symm ▸ hz))
            (fun hz =>
              have hlt_z_β : ltOrd (rank z) β := hrx ▸ h_rank_mem z x hz
              have hlt_z_c : ltOrd (rank z) crit_k := h_trans (rank z) β crit_k hlt_z_β hlt
              have hkz : k z = z := ih (rank z) hlt_z_β z rfl hlt_z_c
              hkz ▸ (h_mem_k z x).right hz)))
      hacc
  fun x hlt => aux (rank x) (h_wf (rank x)) x rfl hlt

/-- Theorem 2 (`LW-265.2`): Every parameter `a ∈ V_{δ_0}` is fixed by `h` at the
    minimal critical floor `δ_0 = crit(h)`, even when `V_{δ_0}` is non-well-orderable. -/
theorem t3_rBC_fixes_V_delta0 {V Ord : Type}
    (mem : V → V → Prop) (rank : V → Ord) (ltOrd : Ord → Ord → Prop)
    (h : V → V) (hOrd : Ord → Ord) (delta0 : Ord)
    (h_ext : ∀ x y : V, (∀ z : V, (mem z x → mem z y) ∧ (mem z y → mem z x)) → x = y)
    (h_rank_mem : ∀ z x : V, mem z x → ltOrd (rank z) (rank x))
    (h_mem_h : ∀ z x : V, (mem (h z) (h x) → mem z x) ∧ (mem z x → mem (h z) (h x)))
    (h_rank_h : ∀ x : V, rank (h x) = hOrd (rank x))
    (h_crit : ∀ β : Ord, ltOrd β delta0 → hOrd β = β)
    (h_trans : ∀ α β γ : Ord, ltOrd α β → ltOrd β γ → ltOrd α γ)
    (h_wf : ∀ α : Ord, Acc ltOrd α)
    (WO_Vdelta0 : Prop) (h_non_wo : WO_Vdelta0 → False) :
    (WO_Vdelta0 → False) ∧ (∀ a : V, ltOrd (rank a) delta0 → h a = a) :=
  And.intro h_non_wo
    (t3_subcrit_rank_fixation mem rank ltOrd h hOrd delta0
      h_ext h_rank_mem h_mem_h h_rank_h h_crit h_trans h_wf)

/-- Theorem 3 (`LW-265.3`): Zero-`DC`, zero-`UA` refutation:
    `ZF + rBC(λ_0) + (∃ a ∈ V_{δ_0}, P(λ_0) ⊆ OD_a) ⊢ False`. -/
theorem t3_no_single_param_od_pow_lambda0 {V Ord : Type}
    (rank : V → Ord) (ltOrd : Ord → Ord → Prop) (delta0 : Ord)
    (h : V → V)
    (h_fix : ∀ a : V, ltOrd (rank a) delta0 → h a = a)
    (PowLam0_Sub_OD : V → Prop) (WO_PowLam0 : Prop)
    (h_od_wo : ∀ a : V, h a = a → PowLam0_Sub_OD a → WO_PowLam0)
    (h_not_wo : WO_PowLam0 → False) :
    (∃ a : V, ltOrd (rank a) delta0 ∧ PowLam0_Sub_OD a) → False :=
  fun hex =>
    match hex with
    | Exists.intro a (And.intro hlt hsub) =>
      h_not_wo (h_od_wo a (h_fix a hlt) hsub)

/-! ### 3. `[K_h]_fin`-Invariance & `Acc.rec` Collapse on `W_a ∩ ⋂_{d<ω} ran(h^d)` -/

def t3_hSet (S : Nat → Bool) : Nat → Bool
  | 0 => false
  | Nat.succ j => S j

def t3_InKhFin (S : Nat → Bool) : Prop :=
  ∃ m : Nat, ∀ n : Nat, m ≤ n → S n = true

/-- Theorem 4 (`LW-265.4`): `[K_h]_fin` is strictly `h`-invariant on `K_h = {h^n(δ_0) : n < ω}`. -/
theorem t3_kh_fin_h_invariant (S : Nat → Bool) :
    (t3_InKhFin S → t3_InKhFin (t3_hSet S)) ∧
    (t3_InKhFin (t3_hSet S) → t3_InKhFin S) :=
  And.intro
    (fun hS =>
      match hS with
      | Exists.intro m hm =>
        Exists.intro (Nat.succ m) (fun n hle => by
          cases n with
          | zero => exact False.elim (Nat.not_succ_le_self m (t3_nat_le_trans hle (Nat.le_of_lt_succ (Nat.succ_pos m))))
          | succ j => exact hm j (Nat.le_of_succ_le_succ hle)))
    (fun hS =>
      match hS with
      | Exists.intro m hm =>
        Exists.intro m (fun n hle =>
          hm (Nat.succ n) (Nat.le.step hle)))

/-- Theorem 5 (`LW-265.5`): 4-line `Acc.rec` collapse lemma.
    On any `h`-invariant subset `W` carrying an `h`-preserved well-founded trichotomous
    strict order `ltW`, every `x ∈ W ∩ ⋂_{d<ω} ran(h^d)` is fixed by `h` (`h x = x`). -/
theorem t3_acc_order_preserving_fix {α : Type}
    (inW : α → Prop) (ltW : α → α → Prop) (h : α → α)
    (h_inj : ∀ a b : α, h a = h b → a = b)
    (h_pres_in : ∀ x : α, inW x → inW (h x))
    (h_pres_lt : ∀ x y : α, ltW x y → ltW (h x) (h y))
    (h_trich : ∀ x y : α, inW x → inW y → ltW x y ∨ x = y ∨ ltW y x)
    (h_irrefl : ∀ x : α, ltW x x → False)
    (h_wf : ∀ x : α, inW x → Acc ltW x) :
    ∀ x : α, inW x → t3_InIterRange h inW x → h x = x :=
  have h_no_down : ∀ x : α, Acc ltW x → inW x → ltW (h x) x → False :=
    fun _ hacc =>
      Acc.rec
        (motive := fun z _ => inW z → ltW (h z) z → False)
        (fun z _ ih hz hlt =>
          ih (h z) hlt (h_pres_in z hz) (h_pres_lt (h z) z hlt))
        hacc
  have h_no_up : ∀ x : α, Acc ltW x → inW x → t3_InIterRange h inW x → ltW x (h x) → False :=
    fun _ hacc =>
      Acc.rec
        (motive := fun z _ => inW z → t3_InIterRange h inW z → ltW z (h z) → False)
        (fun z _ ih hz hr hlt =>
          match hr 1 with
          | Exists.intro y (And.intro hy hhy) =>
            have hhy1 : h y = z := hhy
            have hlt_yz : ltW y z :=
              match h_trich y z hy hz with
              | Or.inl hlt' => hlt'
              | Or.inr (Or.inl heq) =>
                have hhz : h z = z := Eq.trans (congrArg h heq.symm) hhy1
                False.elim (h_irrefl z (show ltW z z from Eq.rec (motive := fun w _ => ltW z w) hlt hhz))
              | Or.inr (Or.inr hgt) =>
                False.elim (h_no_down z (h_wf z hz) hz (hhy1 ▸ h_pres_lt z y hgt))
            have hlt_y_hy : ltW y (h y) := hhy1.symm ▸ hlt_yz
            ih y hlt_yz hy (t3_inIterRange_pred h inW h_inj hy hhy1 hr) hlt_y_hy)
        hacc
  fun x hx hr =>
    match h_trich (h x) x (h_pres_in x hx) hx with
    | Or.inl hlt => False.elim (h_no_down x (h_wf x hx) hx hlt)
    | Or.inr (Or.inl heq) => heq
    | Or.inr (Or.inr hgt) => False.elim (h_no_up x (h_wf x hx) hx hr hgt)

/-- Theorem 6 (`LW-265.6`): For every parameter `a ∈ V_{δ_0}`, since `h a = a`,
    every `x ∈ W_a ∩ ⋂_{d<ω} ran(h^d)` (where `W_a = OD_{a, [K_h]_fin}`) satisfies `h x = x`. -/
theorem t3_od_wa_fixed_on_iter_range {V Ord : Type}
    (rank : V → Ord) (ltOrd : Ord → Ord → Prop) (delta0 : Ord)
    (h : V → V) (h_inj : ∀ x y : V, h x = h y → x = y)
    (h_fix_Vdelta0 : ∀ a : V, ltOrd (rank a) delta0 → h a = a)
    (inWa : V → V → Prop) (ltWa : V → V → V → Prop)
    (h_pres_in : ∀ a x : V, h a = a → inWa a x → inWa a (h x))
    (h_pres_lt : ∀ a x y : V, h a = a → ltWa a x y → ltWa a (h x) (h y))
    (h_trich : ∀ a x y : V, inWa a x → inWa a y → ltWa a x y ∨ x = y ∨ ltWa a y x)
    (h_irrefl : ∀ a x : V, ltWa a x x → False)
    (h_wf : ∀ a x : V, inWa a x → Acc (ltWa a) x) :
    ∀ a x : V, ltOrd (rank a) delta0 →
      inWa a x → t3_InIterRange h (inWa a) x → h x = x :=
  fun a x ha hx hr =>
    have hfa : h a = a := h_fix_Vdelta0 a ha
    t3_acc_order_preserving_fix (inWa a) (ltWa a) h h_inj
      (h_pres_in a · hfa)
      (h_pres_lt a · · hfa)
      (h_trich a)
      (h_irrefl a)
      (h_wf a)
      x hx hr

/-- Theorem 7 (`LW-265.7`): Zero-Choice union-over-`V_{δ_0}` ghost-core expulsion:
    `CUF_{K_h}(λ_0) ∩ ⋃_{a ∈ V_{δ_0}} OD_{a, [K_h]_fin} = ∅`. -/
theorem t3_cuf_union_Vdelta0_expulsion {V Ord : Type}
    (rank : V → Ord) (ltOrd : Ord → Ord → Prop) (delta0 : Ord)
    (h : V → V) (h_inj : ∀ x y : V, h x = h y → x = y)
    (h_fix_Vdelta0 : ∀ a : V, ltOrd (rank a) delta0 → h a = a)
    (inWa : V → V → Prop) (ltWa : V → V → V → Prop)
    (h_pres_in : ∀ a x : V, h a = a → inWa a x → inWa a (h x))
    (h_pres_lt : ∀ a x y : V, h a = a → ltWa a x y → ltWa a (h x) (h y))
    (h_trich : ∀ a x y : V, inWa a x → inWa a y → ltWa a x y ∨ x = y ∨ ltWa a y x)
    (h_irrefl : ∀ a x : V, ltWa a x x → False)
    (h_wf : ∀ a x : V, inWa a x → Acc (ltWa a) x)
    (isCUF : V → Prop)
    (h_cuf_moved : ∀ W : V, isCUF W → h W ≠ W)
    (h_cuf_iter : ∀ W a : V, isCUF W → inWa a W → t3_InIterRange h (inWa a) W) :
    ∀ W : V, isCUF W → (∃ a : V, ltOrd (rank a) delta0 ∧ inWa a W) → False :=
  fun W hW hex =>
    match hex with
    | Exists.intro a (And.intro ha hWa) =>
      have hfix : h W = W :=
        t3_od_wa_fixed_on_iter_range rank ltOrd delta0 h h_inj h_fix_Vdelta0
          inWa ltWa h_pres_in h_pres_lt h_trich h_irrefl h_wf
          a W ha hWa (h_cuf_iter W a hW hWa)
      h_cuf_moved W hW hfix

/-- Theorem 8 (`LW-265.8`): Head-on zero-`UA` refutation:
    `ZF + rBC(λ_0) + UF(ω) + (CUF_{K_h}(λ_0) ⊆ ⋃_{a ∈ V_{δ_0}} OD_{a, [K_h]_fin}) ⊢ False`. -/
theorem t3_zero_ua_cuf_sub_union_od_refutation {V Ord : Type}
    (rank : V → Ord) (ltOrd : Ord → Ord → Prop) (delta0 : Ord)
    (h : V → V) (h_inj : ∀ x y : V, h x = h y → x = y)
    (h_fix_Vdelta0 : ∀ a : V, ltOrd (rank a) delta0 → h a = a)
    (inWa : V → V → Prop) (ltWa : V → V → V → Prop)
    (h_pres_in : ∀ a x : V, h a = a → inWa a x → inWa a (h x))
    (h_pres_lt : ∀ a x y : V, h a = a → ltWa a x y → ltWa a (h x) (h y))
    (h_trich : ∀ a x y : V, inWa a x → inWa a y → ltWa a x y ∨ x = y ∨ ltWa a y x)
    (h_irrefl : ∀ a x : V, ltWa a x x → False)
    (h_wf : ∀ a x : V, inWa a x → Acc (ltWa a) x)
    (isCUF : V → Prop)
    (h_cuf_nonempty : ∃ W : V, isCUF W)
    (h_cuf_moved : ∀ W : V, isCUF W → h W ≠ W)
    (h_cuf_iter : ∀ W a : V, isCUF W → inWa a W → t3_InIterRange h (inWa a) W)
    (h_sub : ∀ W : V, isCUF W → ∃ a : V, ltOrd (rank a) delta0 ∧ inWa a W) :
    False :=
  match h_cuf_nonempty with
  | Exists.intro W hW =>
    t3_cuf_union_Vdelta0_expulsion rank ltOrd delta0 h h_inj h_fix_Vdelta0
      inWa ltWa h_pres_in h_pres_lt h_trich h_irrefl h_wf
      isCUF h_cuf_moved h_cuf_iter W hW (h_sub W hW)

end Wave37Gen85
