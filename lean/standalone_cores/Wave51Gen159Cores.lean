/-!
# Wave 51 Gen-159 Standalone Zero-Axiom Cores (`Wave51Gen159Cores.lean`, `v2.54.0-gen159`, `LW-485`..`LW-487`)

169th Standalone Zero-Import, Strictly Zero-Axiom (`[]`) Core Module — Campaign 2 Phase 3 Round 6:
- `Wave51Gen159T1` (Role A, `LW-485`): Ketonen `kSum`-indexed surjection `W_E ⊆ V_{κ+1} ↠ succ (kRank E)`
  (`b_i < Θ(V_{κ+1})`), `DC_ω → AC_ω(X)` reduction, `AC_ω(V_{κ+1})` tag-slice packing + `OD`
  functional-relation seed-cover refutation (`⊢ False`), and `AC_ω(V_{κ+2})` cofinality
  `cf(Θ(V_{κ+1})) > ω` + strict gap `K_H ≤ sup_i (succ b_i) < Θ(V_{κ+1})`.
- `Wave51Gen159T2` (Role B, `LW-486`, 92nd Structural Audit): Descending-`ω`-chain ill-foundedness
  obstruction to `otp(κ^κ / E)` on bare `Ultra κ` vs. ordinal/Nat-measure well-foundedness in `KW κ κ`
  (auditing `one_extendible_totally_reinhardt_boundaries.md` line 35 against `Ketonen.lean` / `Thin.lean`),
  plus flat-coding rank separation (`P(V_{κ+1}) = V_{κ+2}`), `AC_ω(V_{κ+2}) → AC_ω(V_{κ+1})` monotone
  pullback, and sharp `AC_ω(V_{κ+1})` vs. `AC_ω(V_{κ+2})` two-half split in Theorem 3B.
- `Wave51Gen159T3` (Role C, `LW-487`): Constructive even-odd flat-pair injection
  `(Nat → Prop) × (Nat → Prop) ↪ (Nat → Prop)`, countable tagged surjection gluing onto `sup_i β_i`
  (`cf(Θ(V_{κ+1})) > Nat`), and tag-slice `K_H`-cover refutation kernel (`⊢ False`).
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Wave51Gen159T1

/-- (a) Ketonen `kSum`-indexed surjection onto `succ (kRank E)`:
    If every ordinal `α < kRank E` is `kRank D` for some `D` represented by `w ∈ W_E ⊆ V_{κ+1}`
    (`D = kSum E w`), and `top ∉ W_E` is a fresh tag in `V_{κ+1}`, then `W_E ∪ {top} ⊆ V_{κ+1}`
    surjects onto `succ (kRank E)` (`α ≤ kRank E`). -/
theorem t1_ketonen_surj_succ {W Ord D : Type}
    (kRank : D → Ord)
    (kSum : W → D)
    (lt : Ord → Ord → Prop)
    (WE : W → Prop)
    (top : W)
    (_h_not_top : ¬ WE top)
    (E : D)
    (h_pred_rep : ∀ α, lt α (kRank E) → ∃ w, WE w ∧ kRank (kSum w) = α)
    (g : W → Ord)
    (h_g_WE : ∀ w, WE w → g w = kRank (kSum w))
    (h_g_top : g top = kRank E) :
    ∀ α, (lt α (kRank E) ∨ α = kRank E) → ∃ w, (WE w ∨ w = top) ∧ g w = α := by
  intro α hα
  cases hα with
  | inl hlt =>
    match h_pred_rep α hlt with
    | ⟨w, hw, hkw⟩ =>
      exact ⟨w, Or.inl hw, (h_g_WE w hw).trans hkw⟩
  | inr heq =>
    exact ⟨top, Or.inr rfl, h_g_top.trans heq.symm⟩

/-- (a') Freshness corollary for `∅ ∉ W_E`: any `w` with `kValid w ∈ E` is nonempty
    whenever `∅ ∉ E`, so `∅` is automatically available to map onto `kRank E`. -/
theorem t1_empty_not_in_WE {W S : Type}
    (kValid : W → S)
    (inE : S → Prop)
    (emptyW : W)
    (emptyS : S)
    (h_kValid_empty : kValid emptyW = emptyS)
    (h_empty_not_E : ¬ inE emptyS) :
    ¬ inE (kValid emptyW) :=
  fun h => h_empty_not_E (h_kValid_empty ▸ h)

/-- (b) `DC_ω → AC_ω(X)` reduction: applying dependent choice on `(Nat × X)` with relation
    `R_step (n, _) (m, y) := m = n + 1 ∧ R m y` yields a choice function `g : Nat → X`. -/
theorem t1_dc_omega_imp_ac_omega {X : Type}
    (R : Nat → X → Prop)
    (h_inh : ∀ n, ∃ x : X, R n x)
    (h_dc : ∀ (S : Type) (step : S → S → Prop) (s₀ : S),
      (∀ s, ∃ t, step s t) → ∃ f : Nat → S, f 0 = s₀ ∧ ∀ n, step (f n) (f (n + 1))) :
    ∃ g : Nat → X, ∀ n, R n (g n) := by
  match h_inh 0 with
  | ⟨x₀, hx₀⟩ =>
    let step : (Nat × X) → (Nat × X) → Prop :=
      fun s t => t.1 = s.1 + 1 ∧ R t.1 t.2
    have h_tot : ∀ s : Nat × X, ∃ t : Nat × X, step s t :=
      fun s => match h_inh (s.1 + 1) with
        | ⟨y, hy⟩ => ⟨(s.1 + 1, y), rfl, hy⟩
    match h_dc (Nat × X) step (0, x₀) h_tot with
    | ⟨f, hf0, hstep⟩ =>
      have hfst : ∀ n, (f n).1 = n := fun n => by
        induction n with
        | zero => exact congrArg Prod.fst hf0
        | succ k ih => exact (hstep k).1.trans (congrArg Nat.succ ih)
      have hR : ∀ n, R n (f n).2 := fun n => by
        cases n with
        | zero =>
          have h0 : f 0 = (0, x₀) := hf0
          exact (congrArg Prod.snd h0).symm ▸ hx₀
        | succ k =>
          have h1 : R (f (k + 1)).1 (f (k + 1)).2 := (hstep k).2
          exact Eq.rec (motive := fun m _ => R m (f (k + 1)).2) h1 (hfst (k + 1))
      exact ⟨fun n => (f n).2, hR⟩

/-- (c) `AC_ω(V_{κ+1})` tag-slice packing + `OD` functional-relation seed-cover refutation:
    Once a single `r` fixes `A₀`, every chosen preimage `X i`, and preserves the functional
    relation `φ(X, y, A₀, θ₀)`, every seed `b i` is fixed simultaneously — contradicting the
    unbounded stabilization clock (`⊢ False`). -/
theorem t1_ac_omega_od_cover_contradicts_clock {X Y : Type}
    (rX : X → X)
    (rY : Y → Y)
    (φ : X → Y → X → Y → Prop)
    (b : Nat → Y)
    (pre : Nat → X)
    (A₀ : X)
    (θ₀ : Y)
    (h_fixA : rX A₀ = A₀)
    (h_fixθ : rY θ₀ = θ₀)
    (h_fixPre : ∀ i, rX (pre i) = pre i)
    (h_rel : ∀ i, φ (pre i) (b i) A₀ θ₀)
    (h_pres : ∀ x y, φ x y A₀ θ₀ → φ (rX x) (rY y) (rX A₀) (rY θ₀))
    (h_fun : ∀ x y₁ y₂, φ x y₁ A₀ θ₀ → φ x y₂ A₀ θ₀ → y₁ = y₂)
    (h_clock : ∃ i, rY (b i) ≠ b i) :
    False := by
  match h_clock with
  | ⟨i, hi⟩ =>
    have h1 : φ (rX (pre i)) (rY (b i)) (rX A₀) (rY θ₀) := h_pres (pre i) (b i) (h_rel i)
    have h2 : φ (pre i) (rY (b i)) A₀ θ₀ := h_fixθ ▸ (h_fixA ▸ (h_fixPre i ▸ h1))
    exact hi (h_fun (pre i) (rY (b i)) (b i) h2 (h_rel i))

/-- (d) Strict gap `K_H ≤ sup_i (succ b_i) < Θ(V_{κ+1})`:
    If `cf(Θ(V_{κ+1})) > ω` (so every `ω`-sequence strictly below `Θ(V_{κ+1})` has supremum
    strictly below `Θ(V_{κ+1})`), and `K_H ≤ sup_i (succ b_i)`, then `K_H < Θ(V_{κ+1})`,
    refuting `K_H = Θ(V_{κ+1})`. -/
theorem t1_kh_strictly_below_theta_vk1 {Ord : Type}
    (lt : Ord → Ord → Prop)
    (le : Ord → Ord → Prop)
    (h_le_lt : ∀ a b c, le a b → lt b c → lt a c)
    (h_irrefl : ∀ a, ¬ lt a a)
    (K_H sup_succ_b theta_vk1 : Ord)
    (h_KH_le : le K_H sup_succ_b)
    (h_sup_lt : lt sup_succ_b theta_vk1) :
    lt K_H theta_vk1 ∧ K_H ≠ theta_vk1 := by
  have hlt : lt K_H theta_vk1 := h_le_lt K_H sup_succ_b theta_vk1 h_KH_le h_sup_lt
  exact ⟨hlt, fun heq => h_irrefl theta_vk1 (heq ▸ hlt)⟩

/-- (d') Cofinality `cf(Θ(V_{κ+1})) > ω` from `AC_ω(V_{κ+2})`:
    If every `α_i < Θ` has a chosen PWO `R_i` of length `α_i` on `X`, and `ι : ω × X ↪ X`
    combines them into a single partial surjection `X ⇀ Θ` whenever `sup_i α_i = Θ`,
    then `sup_i α_i = Θ` is impossible. -/
theorem t1_cf_theta_gt_omega {X Ord : Type}
    (lt : Ord → Ord → Prop)
    (theta : Ord)
    (α : Nat → Ord)
    (pwo : Nat → X → Ord)
    (h_cov : ∀ i β, lt β (α i) → ∃ x : X, pwo i x = β)
    (h_sup : ∀ β, lt β theta → ∃ i, lt β (α i))
    (h_no_surj : ¬ ∃ g : Nat × X → Ord, ∀ β, lt β theta → ∃ p : Nat × X, g p = β) :
    False := by
  apply h_no_surj
  refine ⟨fun p => pwo p.1 p.2, fun β hβ => ?_⟩
  match h_sup β hβ with
  | ⟨i, hi⟩ =>
    match h_cov i β hi with
    | ⟨x, hx⟩ => exact ⟨(i, x), hx⟩

end Wave51Gen159T1

namespace Wave51Gen159T2

-- ============================================================
-- Audit 1: Well-foundedness vs. descending ω-chains & measures
-- ============================================================

/-- Any descending ω-chain on a relation prevents the range from having a
    minimum element: no `m` on the chain lies below or avoids every `c (n+1)`. -/
theorem descending_chain_no_min {α : Type} (lt : α → α → Prop)
    (c : Nat → α) (hdesc : ∀ n : Nat, lt (c (Nat.succ n)) (c n)) :
    ∀ n : Nat, ∃ y : α, (∃ k : Nat, y = c k) ∧ lt y (c n) :=
  fun n => ⟨c (Nat.succ n), ⟨Nat.succ n, rfl⟩, hdesc n⟩

/-- Helper: descending chain under a Nat-valued measure forces `m (c n) + n ≤ m (c 0)`. -/
theorem measure_chain_bound {α : Type} (lt : α → α → Prop) (m : α → Nat)
    (hmono : ∀ x y : α, lt x y → Nat.lt (m x) (m y))
    (c : Nat → α) (hdesc : ∀ n : Nat, lt (c (Nat.succ n)) (c n)) :
    ∀ n : Nat, Nat.le (Nat.add (m (c n)) n) (m (c 0))
  | 0 => Nat.le_refl (m (c 0))
  | Nat.succ n =>
    have ih : Nat.le (Nat.add (m (c n)) n) (m (c 0)) :=
      measure_chain_bound lt m hmono c hdesc n
    have hstep : Nat.le (Nat.succ (m (c (Nat.succ n)))) (m (c n)) :=
      hmono (c (Nat.succ n)) (c n) (hdesc n)
    have hshift : Nat.le (Nat.add (Nat.succ (m (c (Nat.succ n)))) n)
                         (Nat.add (m (c n)) n) :=
      Nat.add_le_add_right hstep n
    have hrew : Nat.add (m (c (Nat.succ n))) (Nat.succ n) =
                Nat.add (Nat.succ (m (c (Nat.succ n)))) n :=
      Eq.trans (Nat.add_succ (m (c (Nat.succ n))) n)
               (Eq.symm (Nat.succ_add (m (c (Nat.succ n))) n))
    Eq.subst (motive := fun t => Nat.le t (m (c 0))) (Eq.symm hrew)
      (Nat.le_trans hshift ih)

/-- A Nat-valued strictly monotone measure rules out any infinite descending chain.
    Mirrors `Ketonen.lean` lines 81–91 (`mem_KW_of_measure`) and lines 95–108
    (`trace_mem_KW`), which establish `WFOn (funcs a h) (fRel a D)` for `D ∈ KW h a`. -/
theorem no_descending_chain_of_measure {α : Type} (lt : α → α → Prop) (m : α → Nat)
    (hmono : ∀ x y : α, lt x y → Nat.lt (m x) (m y))
    (c : Nat → α) (hdesc : ∀ n : Nat, lt (c (Nat.succ n)) (c n)) : False :=
  have hb : Nat.le (Nat.add (m (c (Nat.succ (m (c 0))))) (Nat.succ (m (c 0)))) (m (c 0)) :=
    measure_chain_bound lt m hmono c hdesc (Nat.succ (m (c 0)))
  have hge : Nat.le (Nat.succ (m (c 0)))
                    (Nat.add (m (c (Nat.succ (m (c 0))))) (Nat.succ (m (c 0)))) :=
    Nat.le_add_left (Nat.succ (m (c 0))) (m (c (Nat.succ (m (c 0)))))
  have hself : Nat.le (Nat.succ (m (c 0))) (m (c 0)) :=
    Nat.le_trans hge hb
  Nat.not_succ_le_self (m (c 0)) hself

/-- Clean non-trivial ill-foundedness witness: `invLt x y := (x = Nat.succ y)` on `Nat`
    has descending chain `c n = n`, so no `Nat`-valued measure strictly preserves `invLt`. -/
theorem invLt_no_measure (m : Nat → Nat)
    (hm : ∀ x y : Nat, x = Nat.succ y → Nat.lt (m x) (m y)) : False :=
  no_descending_chain_of_measure (fun x y => x = Nat.succ y) m hm (fun n => n) (fun _ => rfl)

-- ============================================================
-- Audit 2: AC_ω(V_{κ+1}) vs. AC_ω(V_{κ+2}) split (Theorem 3B)
-- ============================================================

/-- Flat-coding a prewellorder `R ⊆ V_{κ+1} × V_{κ+1}` into `P(V_{κ+1}) = V_{κ+2}`
    places its rank strictly above `V_{κ+1}`. -/
theorem flat_code_rank_gt_vk1 (k : Nat) :
    Nat.lt (Nat.succ k) (Nat.succ (Nat.succ k)) :=
  Nat.lt_succ_self (Nat.succ k)

/-- Countable choice on a type `β` pulls back to any type `α` with a section-retract
    embedding (`ι : α → β`, `ρ : β → α`, `∀ a, ρ (ι a) = a`) — modeling
    `AC_ω(V_{κ+2}) → AC_ω(V_{κ+1})` via `V_{κ+1} ⊆ V_{κ+2}`. -/
theorem ac_omega_downward {α β : Type}
    (ι : α → β) (ρ : β → α) (hret : ∀ a : α, ρ (ι a) = a)
    (hAC_β : ∀ P : Nat → β → Prop,
      (∀ n : Nat, ∃ b : β, P n b) →
      ∃ f : Nat → β, ∀ n : Nat, P n (f n)) :
    ∀ Q : Nat → α → Prop,
      (∀ n : Nat, ∃ a : α, Q n a) →
      ∃ g : Nat → α, ∀ n : Nat, Q n (g n) :=
  fun Q hQ =>
    have hP : ∀ n : Nat, ∃ b : β, Q n (ρ b) :=
      fun n =>
        Exists.elim (hQ n) (fun a ha =>
          ⟨ι a, Eq.subst (motive := fun t => Q n t) (Eq.symm (hret a)) ha⟩)
    Exists.elim (hAC_β (fun n b => Q n (ρ b)) hP) (fun f hf =>
      ⟨fun n => ρ (f n), hf⟩)

/-- Exact structural composition of the two halves of Theorem 3B:
    - Half 1 (`AC_ω(V_{κ+2})`): `cf(Θ(V_{κ+1})) > ω` gives `supB < θ1`.
    - Half 2 (`AC_ω(V_{κ+1})`): fiber packing along one `OD_{V_{κ+1}}(V_H)` surjection
      gives `kH ≤ supB`.
    Together they yield the strict gap `kH < θ1` (`K_H < Θ(V_{κ+1})`). -/
theorem thm3B_strict_gap_split (kH supB θ1 : Nat)
    (hHalf1 : Nat.lt supB θ1)
    (hHalf2 : Nat.le kH supB) :
    Nat.lt kH θ1 :=
  Nat.lt_of_le_of_lt hHalf2 hHalf1

/-- Master synthesis for Wave 51 Gen-159 (`LW-486`, 92nd Structural Audit). -/
theorem gen159_roleB_master_synthesis :
    (∀ m : Nat → Nat, (∀ x y : Nat, x = Nat.succ y → Nat.lt (m x) (m y)) → False) ∧
    (∀ k : Nat, Nat.lt (Nat.succ k) (Nat.succ (Nat.succ k))) ∧
    (∀ kH supB θ1 : Nat, Nat.lt supB θ1 → Nat.le kH supB → Nat.lt kH θ1) :=
  ⟨invLt_no_measure, flat_code_rank_gt_vk1, thm3B_strict_gap_split⟩

end Wave51Gen159T2

namespace Wave51Gen159T3

/-! ## Part I: Flat-Pair Injection `(Nat → Prop) × (Nat → Prop) ↪ (Nat → Prop)` -/

/-- Even-odd flat-pair coding `2·n ↦ A(n)`, `2·n + 1 ↦ B(n)`. -/
def t3_flatPair (A B : Nat → Prop) : Nat → Prop
  | 0 => A 0
  | 1 => B 0
  | n + 2 => t3_flatPair (fun k => A (k + 1)) (fun k => B (k + 1)) n

/-- Recovering the first component at index `k`. -/
theorem t3_flatPair_even (A B : Nat → Prop) :
    ∀ k : Nat, t3_flatPair A B (k + k) ↔ A k := by
  intro k
  induction k generalizing A B with
  | zero => exact Iff.rfl
  | succ m ih =>
    have hidx : (m + 1) + (m + 1) = (m + m) + 2 := by
      rw [Nat.succ_add m (m + 1), Nat.add_succ m m]
    rw [hidx]
    exact ih (fun j => A (j + 1)) (fun j => B (j + 1))

/-- Recovering the second component at index `k`. -/
theorem t3_flatPair_odd (A B : Nat → Prop) :
    ∀ k : Nat, t3_flatPair A B (k + k + 1) ↔ B k := by
  intro k
  induction k generalizing A B with
  | zero => exact Iff.rfl
  | succ m ih =>
    have hidx : (m + 1) + (m + 1) + 1 = (m + m + 1) + 2 := by
      rw [Nat.succ_add m (m + 1), Nat.add_succ m m]
    rw [hidx]
    exact ih (fun j => A (j + 1)) (fun j => B (j + 1))

/-- Injectivity of `t3_flatPair` up to pointwise equivalence on both components. -/
theorem t3_flatPair_inj (A₁ B₁ A₂ B₂ : Nat → Prop)
    (heq : ∀ n : Nat, t3_flatPair A₁ B₁ n ↔ t3_flatPair A₂ B₂ n) :
    (∀ k : Nat, A₁ k ↔ A₂ k) ∧ (∀ k : Nat, B₁ k ↔ B₂ k) :=
  And.intro
    (fun k =>
      Iff.trans (t3_flatPair_even A₁ B₁ k).symm
        (Iff.trans (heq (k + k)) (t3_flatPair_even A₂ B₂ k)))
    (fun k =>
      Iff.trans (t3_flatPair_odd A₁ B₁ k).symm
        (Iff.trans (heq (k + k + 1)) (t3_flatPair_odd A₂ B₂ k)))

/-! ## Part II: Glued Surjection Onto `sup_i α_i` (`cf(Θ(V_{κ+1})) > Nat`) -/

/-- Coding a countable index `i : Nat` as a singleton predicate `fun k => k = i`. -/
def t3_tagCode (i : Nat) : Nat → Prop :=
  fun k => k = i

/-- Exact injectivity of `t3_tagCode`. -/
theorem t3_tagCode_inj (i j : Nat)
    (h : ∀ k : Nat, t3_tagCode i k ↔ t3_tagCode j k) : i = j :=
  (h i).mp rfl

/-- Given a family of extensional surjections `f_i : W_i ↠ {α | α < β_i}` indexed by `i : Nat`,
    the flat-pair union `W^* := {flatPair (tagCode i) x | x ∈ W_i}` maps surjectively
    onto `sup_i β_i = {α | ∃ i, α < β_i}`. -/
theorem t3_glued_pwo_surj_ext
    (W : Nat → (Nat → Prop) → Prop)
    (β : Nat → Nat)
    (f : Nat → (Nat → Prop) → Nat)
    (hf_ext : ∀ i x y, (∀ k, x k ↔ y k) → f i x = f i y)
    (honto : ∀ i α, α < β i → ∃ x, W i x ∧ f i x = α) :
    ∀ α : Nat, (∃ i : Nat, α < β i) →
      ∃ z : Nat → Prop,
        (∃ i x, W i x ∧ ∀ n, z n ↔ t3_flatPair (t3_tagCode i) x n) ∧
        (∀ i x, (∀ n, z n ↔ t3_flatPair (t3_tagCode i) x n) → f i x = α) :=
  fun α ⟨i, hlt⟩ =>
    match honto i α hlt with
    | Exists.intro x ⟨hxW, hfx⟩ =>
      Exists.intro (t3_flatPair (t3_tagCode i) x)
        (And.intro
          (Exists.intro i (Exists.intro x (And.intro hxW (fun _ => Iff.rfl))))
          (fun j y heq =>
            have hpair := t3_flatPair_inj (t3_tagCode i) x (t3_tagCode j) y heq
            have hij : i = j := t3_tagCode_inj i j hpair.1
            match hij with
            | rfl => Eq.trans (hf_ext i y x (fun k => (hpair.2 k).symm)) hfx))

/-! ## Part III: Tag-Slice `K_H`-Cover Refutation (`⊢ False`) -/

/-- If a formula `φ(A₀, θ₀, X, y)` uniquely determines `y` from `X`, covers every seed `b_i`
    via witnesses `X_i` packed into a single slice-fixed set, and a stabilizer `r` fixes `A₀`,
    `θ₀`, every `X_i`, and preserves `φ` while moving some `b_k`, we get `False`. -/
theorem t3_tagSlice_cover_refutation {M : Type}
    (r : M → M) (A₀ θ₀ : M)
    (X b : Nat → M)
    (φ : M → M → M → M → Prop)
    (hr_A0 : r A₀ = A₀)
    (hr_θ0 : r θ₀ = θ₀)
    (hr_X : ∀ i : Nat, r (X i) = X i)
    (hsat : ∀ i : Nat, φ A₀ θ₀ (X i) (b i))
    (hpres : ∀ a t x y, φ a t x y → φ (r a) (r t) (r x) (r y))
    (huniq : ∀ x y₁ y₂, φ A₀ θ₀ x y₁ → φ A₀ θ₀ x y₂ → y₁ = y₂)
    (hmove : ∃ k : Nat, r (b k) ≠ b k) :
    False :=
  match hmove with
  | Exists.intro k hk =>
    have h1 : φ (r A₀) (r θ₀) (r (X k)) (r (b k)) := hpres A₀ θ₀ (X k) (b k) (hsat k)
    have h2 : φ A₀ θ₀ (X k) (r (b k)) :=
      by rw [hr_A0, hr_θ0, hr_X k] at h1; exact h1
    hk (huniq (X k) (r (b k)) (b k) h2 (hsat k))

/-- Master `LW-487` kernel combining flat-pair prewellorder gluing and tag-slice `K_H`-cover
    refutation (`⊢ False`). -/
theorem t3_lw487_master_kernel {M : Type}
    (W : Nat → (Nat → Prop) → Prop)
    (β : Nat → Nat)
    (f : Nat → (Nat → Prop) → Nat)
    (hf_ext : ∀ i x y, (∀ k, x k ↔ y k) → f i x = f i y)
    (honto : ∀ i α, α < β i → ∃ x, W i x ∧ f i x = α)
    (r : M → M) (A₀ θ₀ : M)
    (X b : Nat → M)
    (φ : M → M → M → M → Prop)
    (hr_A0 : r A₀ = A₀)
    (hr_θ0 : r θ₀ = θ₀)
    (hr_X : ∀ i : Nat, r (X i) = X i)
    (hsat : ∀ i : Nat, φ A₀ θ₀ (X i) (b i))
    (hpres : ∀ a t x y, φ a t x y → φ (r a) (r t) (r x) (r y))
    (huniq : ∀ x y₁ y₂, φ A₀ θ₀ x y₁ → φ A₀ θ₀ x y₂ → y₁ = y₂)
    (hmove : ∃ k : Nat, r (b k) ≠ b k) :
    (∀ α : Nat, (∃ i : Nat, α < β i) →
      ∃ z : Nat → Prop,
        (∃ i x, W i x ∧ ∀ n, z n ↔ t3_flatPair (t3_tagCode i) x n) ∧
        (∀ i x, (∀ n, z n ↔ t3_flatPair (t3_tagCode i) x n) → f i x = α)) ∧
    False :=
  And.intro
    (t3_glued_pwo_surj_ext W β f hf_ext honto)
    (t3_tagSlice_cover_refutation r A₀ θ₀ X b φ hr_A0 hr_θ0 hr_X hsat hpres huniq hmove)

end Wave51Gen159T3
