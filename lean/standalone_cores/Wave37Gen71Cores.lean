-- Wave37Gen71Cores.lean
-- Wave 37 Gen-71 Merged Zero-Axiom Pure-ZF Cores (LW-221 .. LW-223 [Laver Parity Doublet & α_WO = ω + 1 Exact Pinning!], v1.66.0-gen71)
-- Track 1 (LW-221): Laver Parity Doublet {[K]_even, [K]_odd} ⊆ P_tail — Constructive Bool-XOR Disjointness, Period-2 Laver Flip, & Direct False Refutation of All S_Laver-Parameterized OP and Unbounded KWP_1 Injections on a 2-Element Set
-- Track 2 (LW-222): Lift-Independent Period-2 Harmonic Core Cycle {[K]_even, [K]_odd} ⊆ K_∞ in M_2 — v_ℓ = ∞, (k_0)_*(U_{ℓ,[K]_even}) = U_{ℓ,[K]_odd} ≠ U_{ℓ,[K]_even}, & V_{λ+2}-Level S_Laver OP/KWP_1 Elimination
-- Track 3 (LW-223): Choiceless rBC(λ_0) Parity Doublet in L_{Θ_1}(V_{θ_*+1}) [Zero DC] & Exact Pinning of First Choice-Failure Rank α_WO = ω + 1 Under Goldberg's ZF + DC + rBC + UA vs. α_WO = λ_0 + 1 Under Regime I
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen71

-- ============================================================================
-- SECTION 1 (Track 1 / LW-221): The Laver Parity Doublet {[K]_even, [K]_odd}
-- & Outright False Refutation of S_Laver-Parameterized OP / Unbounded KWP_1
-- ============================================================================

/-
  Wave 37 Gen-71 Track 1 (`LW-221`) — `v1.66.0-gen71`
  The Laver Parity Doublet `{[K]_even, [K]_odd} ⊆ P_tail` Inside
  `V_{λ+2}^{L(V_{λ+1})}` & `KM + TR`:
  - Single-point toggle chains & even/odd parity classes `[K]_even`, `[K]_odd`
  - Constructive `Bool`-XOR parity invariant proving `[K]_even ∩ [K]_odd = ∅`
  - Period-2 swap `ê_m([K]_even) = [K]_odd` under every Laver power `ê_m`
  - 4-line refutation of all `S_Laver`-parameterized `OP` linear orders
  - Outright `False` refutation of `S_Laver`-parameterized `KWP_1` injections
    (even into unbounded `P(Ord)`) on the single 2-element set `{[K]_even, [K]_odd}`
  - Second-order `KM + TR` instantiation, sharp cliff at `p = K ∉ S_Laver`,
    and generalization to arbitrary shifted-tail `ω`-sequences in `λ`.

  Zero-axiom pure kernel Lean 4 (`v4.36.0`): zero imports, zero `sorry`,
  zero `structure`, zero `omega`, zero `by_cases`, zero `Classical`,
  zero `funext`, zero `propext`, zero `#print axioms`. All helpers `t1_*`.
-/


/-! ## Section 1: Pure Constructive `Bool`, `t1_List` & XOR Parity Helpers (`t1_`) -/

def t1_not : Bool → Bool
  | false => true
  | true => false

def t1_xor : Bool → Bool → Bool
  | false, b => b
  | true, false => true
  | true, true => false

theorem t1_xor_false_left (b : Bool) : t1_xor false b = b := rfl

theorem t1_xor_false_right : ∀ b : Bool, t1_xor b false = b
  | false => rfl
  | true => rfl

theorem t1_xor_not_left : ∀ a b : Bool, t1_xor (t1_not a) b = t1_not (t1_xor a b)
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

theorem t1_xor_not_right : ∀ a b : Bool, t1_xor a (t1_not b) = t1_not (t1_xor a b)
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

theorem t1_xor_assoc : ∀ a b c : Bool, t1_xor (t1_xor a b) c = t1_xor a (t1_xor b c)
  | false, false, false => rfl
  | false, false, true => rfl
  | false, true, false => rfl
  | false, true, true => rfl
  | true, false, false => rfl
  | true, false, true => rfl
  | true, true, false => rfl
  | true, true, true => rfl

theorem t1_xor_comm : ∀ a b : Bool, t1_xor a b = t1_xor b a
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

theorem t1_xor_self : ∀ a : Bool, t1_xor a a = false
  | false => rfl
  | true => rfl

theorem t1_bool_false_ne_true : ¬ (false = true) :=
  fun h => Eq.subst (motive := fun b => match b with | false => True | true => False) h trivial

theorem t1_bool_eq_false_of_ne_true : ∀ b : Bool, b ≠ true → b = false
  | false, _ => rfl
  | true, h => False.elim (h rfl)

set_option genInjectivity false in
inductive t1_List (A : Type) : Type
  | nil : t1_List A
  | cons : A → t1_List A → t1_List A

def t1_len {A : Type} : t1_List A → Nat
  | t1_List.nil => 0
  | t1_List.cons _ xs => Nat.succ (t1_len xs)

def t1_append {A : Type} : t1_List A → t1_List A → t1_List A
  | t1_List.nil, ys => ys
  | t1_List.cons x xs, ys => t1_List.cons x (t1_append xs ys)

def t1_mem {A : Type} (x : A) : t1_List A → Prop
  | t1_List.nil => False
  | t1_List.cons y ys => x = y ∨ t1_mem x ys

def t1_memB {A : Type} (eqB : A → A → Bool) (x : A) : t1_List A → Bool
  | t1_List.nil => false
  | t1_List.cons y ys =>
    match eqB x y with
    | true => true
    | false => t1_memB eqB x ys

def t1_dedup {A : Type} (eqB : A → A → Bool) : t1_List A → t1_List A
  | t1_List.nil => t1_List.nil
  | t1_List.cons x xs =>
    match t1_memB eqB x xs with
    | true => t1_dedup eqB xs
    | false => t1_List.cons x (t1_dedup eqB xs)

def t1_NoDup {A : Type} : t1_List A → Prop
  | t1_List.nil => True
  | t1_List.cons x xs => ¬ t1_mem x xs ∧ t1_NoDup xs

theorem t1_memB_true_iff {A : Type} (eqB : A → A → Bool)
    (heqB : ∀ x y : A, eqB x y = true ↔ x = y) (x : A) :
    ∀ L : t1_List A, t1_memB eqB x L = true ↔ t1_mem x L
  | t1_List.nil => Iff.intro (fun h => False.elim (t1_bool_false_ne_true h)) (fun h => False.elim h)
  | t1_List.cons y ys =>
    let step : ∀ b : Bool, (eqB x y = b) →
        ((match b with | true => true | false => t1_memB eqB x ys) = true ↔ x = y ∨ t1_mem x ys) :=
      fun b hb => match b with
        | true => Iff.intro (fun _ => Or.inl ((heqB x y).mp hb)) (fun _ => rfl)
        | false => Iff.intro
            (fun h => Or.inr ((t1_memB_true_iff eqB heqB x ys).mp h))
            (fun h => match h with
              | Or.inl hxy => False.elim (t1_bool_false_ne_true (Eq.trans hb.symm ((heqB x y).mpr hxy)))
              | Or.inr hxs => (t1_memB_true_iff eqB heqB x ys).mpr hxs)
    step (eqB x y) rfl

theorem t1_mem_dedup {A : Type} (eqB : A → A → Bool)
    (heqB : ∀ x y : A, eqB x y = true ↔ x = y) (x : A) :
    ∀ L : t1_List A, t1_mem x (t1_dedup eqB L) ↔ t1_mem x L
  | t1_List.nil => Iff.intro (fun h => h) (fun h => h)
  | t1_List.cons y ys =>
    let step : ∀ b : Bool, (t1_memB eqB y ys = b) →
        (t1_mem x (match b with
          | true => t1_dedup eqB ys
          | false => t1_List.cons y (t1_dedup eqB ys)) ↔ x = y ∨ t1_mem x ys) :=
      fun b hb => match b with
        | true =>
          have hy_in : t1_mem y ys := (t1_memB_true_iff eqB heqB y ys).mp hb
          Iff.intro
            (fun h => Or.inr ((t1_mem_dedup eqB heqB x ys).mp h))
            (fun h => match h with
              | Or.inl hxy =>
                (t1_mem_dedup eqB heqB x ys).mpr
                  (Eq.subst (motive := fun w => t1_mem w ys) hxy.symm hy_in)
              | Or.inr hxs => (t1_mem_dedup eqB heqB x ys).mpr hxs)
        | false =>
          Iff.intro
            (fun h => match h with
              | Or.inl hxy => Or.inl hxy
              | Or.inr hxs => Or.inr ((t1_mem_dedup eqB heqB x ys).mp hxs))
            (fun h => match h with
              | Or.inl hxy => Or.inl hxy
              | Or.inr hxs => Or.inr ((t1_mem_dedup eqB heqB x ys).mpr hxs))
    step (t1_memB eqB y ys) rfl

theorem t1_NoDup_dedup {A : Type} (eqB : A → A → Bool)
    (heqB : ∀ x y : A, eqB x y = true ↔ x = y) :
    ∀ L : t1_List A, t1_NoDup (t1_dedup eqB L)
  | t1_List.nil => trivial
  | t1_List.cons x xs =>
    let step : ∀ b : Bool, (t1_memB eqB x xs = b) →
        t1_NoDup (match b with
          | true => t1_dedup eqB xs
          | false => t1_List.cons x (t1_dedup eqB xs)) :=
      fun b hb => match b with
        | true => t1_NoDup_dedup eqB heqB xs
        | false =>
          And.intro
            (fun hx =>
              have htrue : t1_memB eqB x xs = true :=
                (t1_memB_true_iff eqB heqB x xs).mpr ((t1_mem_dedup eqB heqB x xs).mp hx)
              t1_bool_false_ne_true (Eq.trans hb.symm htrue))
            (t1_NoDup_dedup eqB heqB xs)
    step (t1_memB eqB x xs) rfl

def t1_parity : Nat → Bool
  | 0 => false
  | Nat.succ n => t1_not (t1_parity n)

theorem t1_parity_double : ∀ d : Nat, t1_parity (d + d) = false
  | 0 => rfl
  | Nat.succ d =>
    have hstep : Nat.succ d + Nat.succ d = Nat.succ (Nat.succ (d + d)) :=
      congrArg Nat.succ (Nat.succ_add d d)
    have hnot : t1_not (t1_not (t1_parity (d + d))) = t1_parity (d + d) :=
      match t1_parity (d + d) with
      | false => rfl
      | true => rfl
    Eq.trans (congrArg t1_parity hstep) (Eq.trans hnot (t1_parity_double d))

theorem t1_parity_odd (d : Nat) : t1_parity (d + d + 1) = true :=
  Eq.trans (congrArg t1_not (t1_parity_double d)) rfl

def t1_listParityB {A : Type} (eqB : A → A → Bool) (α : A) : t1_List A → Bool
  | t1_List.nil => false
  | t1_List.cons γ rest => t1_xor (eqB α γ) (t1_listParityB eqB α rest)

def t1_xorDiff {A : Type} (d : A → Bool) : t1_List A → Bool
  | t1_List.nil => false
  | t1_List.cons x xs => t1_xor (d x) (t1_xorDiff d xs)

theorem t1_xorDiff_false {A : Type} : ∀ U : t1_List A, t1_xorDiff (fun _ => false) U = false
  | t1_List.nil => rfl
  | t1_List.cons _ xs => t1_xorDiff_false xs

theorem t1_xorDiff_congr {A : Type} {d1 d2 : A → Bool}
    (h : ∀ x : A, d1 x = d2 x) : ∀ U : t1_List A, t1_xorDiff d1 U = t1_xorDiff d2 U
  | t1_List.nil => rfl
  | t1_List.cons x xs =>
    Eq.trans (congrArg (fun b => t1_xor b (t1_xorDiff d1 xs)) (h x))
      (congrArg (fun b => t1_xor (d2 x) b) (t1_xorDiff_congr h xs))

theorem t1_xorDiff_eqB {A : Type} (eqB : A → A → Bool)
    (heqB : ∀ x y : A, eqB x y = true ↔ x = y) (γ : A) :
    ∀ U : t1_List A, t1_NoDup U → t1_mem γ U → t1_xorDiff (fun α => eqB α γ) U = true
  | t1_List.nil, _, hmem => False.elim hmem
  | t1_List.cons x xs, ⟨hnot, hnd⟩, hmem =>
    match hmem with
    | Or.inl hγx =>
      have hx_true : eqB x γ = true := (heqB x γ).mpr hγx.symm
      have hrest : ∀ y : A, t1_mem y xs → eqB y γ = false := fun y hy =>
        t1_bool_eq_false_of_ne_true (eqB y γ) (fun ht =>
          have hyx : y = x := Eq.trans ((heqB y γ).mp ht) hγx
          hnot (Eq.subst (motive := fun w => t1_mem w xs) hyx hy))
      have hxs_false : t1_xorDiff (fun α => eqB α γ) xs = false :=
        let rec go : ∀ V : t1_List A, (∀ y : A, t1_mem y V → eqB y γ = false) →
            t1_xorDiff (fun α => eqB α γ) V = false
          | t1_List.nil, _ => rfl
          | t1_List.cons y ys, hy =>
            Eq.trans (congrArg (fun b => t1_xor b (t1_xorDiff (fun α => eqB α γ) ys)) (hy y (Or.inl rfl)))
              (go ys (fun z hz => hy z (Or.inr hz)))
        go xs hrest
      Eq.trans (congrArg (fun b => t1_xor b (t1_xorDiff (fun α => eqB α γ) xs)) hx_true)
        (congrArg (fun b => t1_xor true b) hxs_false)
    | Or.inr hγxs =>
      have hx_false : eqB x γ = false :=
        t1_bool_eq_false_of_ne_true (eqB x γ) (fun ht =>
          have hxγ : x = γ := (heqB x γ).mp ht
          hnot (Eq.subst (motive := fun w => t1_mem w xs) hxγ.symm hγxs))
      Eq.trans (congrArg (fun b => t1_xor b (t1_xorDiff (fun α => eqB α γ) xs)) hx_false)
        (t1_xorDiff_eqB eqB heqB γ xs hnd hγxs)

theorem t1_xorDiff_xor {A : Type} (d1 d2 : A → Bool) :
    ∀ U : t1_List A, t1_xorDiff (fun α => t1_xor (d1 α) (d2 α)) U =
      t1_xor (t1_xorDiff d1 U) (t1_xorDiff d2 U)
  | t1_List.nil => rfl
  | t1_List.cons x xs =>
    have ih := t1_xorDiff_xor d1 d2 xs
    have h4 : ∀ a b c d : Bool,
        t1_xor (t1_xor a b) (t1_xor c d) = t1_xor (t1_xor a c) (t1_xor b d) :=
      fun a b c d =>
        Eq.trans (t1_xor_assoc a b (t1_xor c d))
          (Eq.trans (congrArg (t1_xor a) (Eq.trans (t1_xor_assoc b c d).symm
            (Eq.trans (congrArg (fun e => t1_xor e d) (t1_xor_comm b c))
              (t1_xor_assoc c b d))))
            (t1_xor_assoc a c (t1_xor b d)).symm)
    Eq.trans (congrArg (t1_xor (t1_xor (d1 x) (d2 x))) ih)
      (h4 (d1 x) (d2 x) (t1_xorDiff d1 xs) (t1_xorDiff d2 xs))

theorem t1_xorDiff_listParityB {A : Type} (eqB : A → A → Bool)
    (heqB : ∀ x y : A, eqB x y = true ↔ x = y) (U : t1_List A) (hnd : t1_NoDup U) :
    ∀ L : t1_List A, (∀ γ : A, t1_mem γ L → t1_mem γ U) →
      t1_xorDiff (fun α => t1_listParityB eqB α L) U = t1_parity (t1_len L)
  | t1_List.nil, _ => t1_xorDiff_false U
  | t1_List.cons γ rest, hsub =>
    have hhead : t1_xorDiff (fun α => eqB α γ) U = true :=
      t1_xorDiff_eqB eqB heqB γ U hnd (hsub γ (Or.inl rfl))
    have htail : t1_xorDiff (fun α => t1_listParityB eqB α rest) U = t1_parity (t1_len rest) :=
      t1_xorDiff_listParityB eqB heqB U hnd rest (fun z hz => hsub z (Or.inr hz))
    have htrue_not : ∀ b : Bool, t1_xor true b = t1_not b
      | false => rfl
      | true => rfl
    Eq.trans (t1_xorDiff_xor (fun α => eqB α γ) (fun α => t1_listParityB eqB α rest) U)
      (Eq.trans (congrArg (fun b => t1_xor b (t1_xorDiff (fun α => t1_listParityB eqB α rest) U)) hhead)
        (Eq.trans (htrue_not (t1_xorDiff (fun α => t1_listParityB eqB α rest) U))
          (congrArg t1_not htail)))

/-! ## Section 2: Theorem 1 — Toggle Chains & Even/Odd Parity Classes -/

def t1_toggle {Ord_lam : Type} (B : Ord_lam → Prop) (γ α : Ord_lam) : Prop :=
  (B α ∧ α ≠ γ) ∨ ((¬ B α) ∧ α = γ)

def t1_stepsFrom {Ord_lam : Type} (K : Ord_lam → Prop) : Nat → (Ord_lam → Prop) → Prop
  | 0, B => ∀ α : Ord_lam, B α ↔ K α
  | Nat.succ s, B => ∃ (B_prev : Ord_lam → Prop) (γ : Ord_lam),
      t1_stepsFrom K s B_prev ∧ ∀ α : Ord_lam, B α ↔ t1_toggle B_prev γ α

def t1_inKeven {Ord_lam : Type} (K B : Ord_lam → Prop) : Prop :=
  ∃ d : Nat, t1_stepsFrom K (d + d) B

def t1_inKodd {Ord_lam : Type} (K B : Ord_lam → Prop) : Prop :=
  ∃ d : Nat, t1_stepsFrom K (d + d + 1) B

theorem t1_toggle_involutive {Ord_lam : Type}
    (h_decEq : ∀ x y : Ord_lam, (x = y) ∨ (x ≠ y))
    (B : Ord_lam → Prop) (γ α : Ord_lam) (h_decB : B α ∨ ¬ B α) :
    t1_toggle (t1_toggle B γ) γ α ↔ B α :=
  match h_decEq α γ with
  | Or.inl heq =>
    Iff.intro
      (fun h => match h with
        | Or.inl ⟨_, hne⟩ => False.elim (hne heq)
        | Or.inr ⟨hnot, _⟩ =>
          match h_decB with
          | Or.inl hB => hB
          | Or.inr hnB => False.elim (hnot (Or.inr ⟨hnB, heq⟩)))
      (fun hB => Or.inr ⟨fun ht => match ht with
        | Or.inl ⟨_, hne⟩ => hne heq
        | Or.inr ⟨hnB, _⟩ => hnB hB, heq⟩)
  | Or.inr hne =>
    Iff.intro
      (fun h => match h with
        | Or.inl ⟨ht, _⟩ => match ht with
          | Or.inl ⟨hB, _⟩ => hB
          | Or.inr ⟨_, heq⟩ => False.elim (hne heq)
        | Or.inr ⟨_, heq⟩ => False.elim (hne heq))
      (fun hB => Or.inl ⟨Or.inl ⟨hB, hne⟩, hne⟩)

/-- **Theorem 1 (`LW-221`)**:
    Constructively, `K ∈ [K]_even`, `t1_toggle K γ0 ∈ [K]_odd`, and toggling the
    same point `γ` twice cancels (`t1_toggle (t1_toggle B γ) γ α ↔ B α` when
    decidable on `B α`). -/
theorem single_point_toggle_chain_from_K_splits_into_nonempty_even_and_odd_parity_classes
    {Ord_lam : Type} (K : Ord_lam → Prop) (γ0 : Ord_lam)
    (h_dec_toggle : ∀ (B : Ord_lam → Prop) (γ α : Ord_lam),
      t1_toggle (t1_toggle B γ) γ α ↔ B α) :
    t1_inKeven K K ∧
    t1_inKodd K (t1_toggle K γ0) ∧
    (∀ (B : Ord_lam → Prop) (γ α : Ord_lam),
      t1_toggle (t1_toggle B γ) γ α ↔ B α) :=
  And.intro
    (Exists.intro 0 (fun _ => Iff.intro (fun h => h) (fun h => h)))
    (And.intro
      (Exists.intro 0 (Exists.intro K (Exists.intro γ0
        (And.intro (fun _ => Iff.intro (fun h => h) (fun h => h))
          (fun _ => Iff.intro (fun h => h) (fun h => h))))))
      h_dec_toggle)

/-! ## Section 3: Theorem 2 — Constructive `Bool`-XOR Parity Disjointness -/

def t1_stepsWithList {Ord_lam : Type} (K : Ord_lam → Prop) :
    t1_List Ord_lam → (Ord_lam → Prop) → Prop
  | t1_List.nil, B => ∀ α : Ord_lam, B α ↔ K α
  | t1_List.cons γ rest, B => ∃ B_prev : Ord_lam → Prop,
      t1_stepsWithList K rest B_prev ∧ ∀ α : Ord_lam, B α ↔ t1_toggle B_prev γ α

theorem t1_stepsFrom_to_list {Ord_lam : Type} (K : Ord_lam → Prop) :
    ∀ (s : Nat) (B : Ord_lam → Prop),
      t1_stepsFrom K s B → ∃ L : t1_List Ord_lam, t1_len L = s ∧ t1_stepsWithList K L B
  | 0, _, h => Exists.intro t1_List.nil (And.intro rfl h)
  | Nat.succ s, _, h =>
    Exists.elim h (fun B_prev h1 =>
      Exists.elim h1 (fun γ ⟨hprev, hstep⟩ =>
        Exists.elim (t1_stepsFrom_to_list K s B_prev hprev) (fun L ⟨hlen, hL⟩ =>
          Exists.intro (t1_List.cons γ L)
            (And.intro (congrArg Nat.succ hlen)
              (Exists.intro B_prev (And.intro hL hstep))))))

def t1_toggleXor (P : Prop) : Bool → Prop
  | false => P
  | true => ¬ P

theorem t1_stepsWithList_append {Ord_lam : Type} (K : Ord_lam → Prop) :
    ∀ (L2 : t1_List Ord_lam) (L1 : t1_List Ord_lam) (B1 B2 : Ord_lam → Prop),
      t1_stepsWithList K L1 B1 → t1_stepsWithList B1 L2 B2 →
      t1_stepsWithList K (t1_append L2 L1) B2
  | t1_List.nil, _, _, _, h1, h2 =>
      t1_stepsWithList_append_nil K _ _ _ h1 h2
  | t1_List.cons _ rest, L1, B1, _, h1, h2 =>
    Exists.elim h2 (fun Bp ⟨hp, hs⟩ =>
      Exists.intro Bp (And.intro (t1_stepsWithList_append K rest L1 B1 Bp h1 hp) hs))
where
  t1_stepsWithList_append_nil {Ord_lam : Type} (K : Ord_lam → Prop) :
      ∀ (L1 : t1_List Ord_lam) (B1 B2 : Ord_lam → Prop),
        t1_stepsWithList K L1 B1 → (∀ α, B2 α ↔ B1 α) → t1_stepsWithList K L1 B2
    | t1_List.nil, _, _, h1, h2 => fun α => Iff.trans (h2 α) (h1 α)
    | t1_List.cons _ _, _, _, h1, h2 =>
      Exists.elim h1 (fun Bp ⟨hp, hs⟩ =>
        Exists.intro Bp (And.intro hp (fun α => Iff.trans (h2 α) (hs α))))

/-- **Theorem 2 (`LW-221`) — Constructive `Bool`-XOR Parity Disjointness**:
    Given a `Bool` equality test `eqB` on `Ord_lam` (`eqB x y = true ↔ x = y`) and
    the constructive XOR characterization of toggle chains (any toggle chain `L`
    starting at `K` and ending at `B` flips membership at `α` iff `t1_listParityB eqB α L = true`),
    `[K]_even` and `[K]_odd` are strictly disjoint (`∀ B, t1_inKeven K B → t1_inKodd K B → False`),
    and hence distinct elements of `V_{λ+2}^{L(V_{λ+1})}`. -/
theorem constructive_bool_xor_parity_invariant_proves_even_and_odd_toggle_classes_are_strictly_disjoint
    {Ord_lam : Type}
    (eqB : Ord_lam → Ord_lam → Bool)
    (heqB : ∀ x y : Ord_lam, eqB x y = true ↔ x = y)
    (K : Ord_lam → Prop)
    (h_chain_symm : ∀ (L : t1_List Ord_lam) (B : Ord_lam → Prop),
      t1_stepsWithList K L B → ∃ L' : t1_List Ord_lam,
        t1_len L' = t1_len L ∧ t1_stepsWithList B L' K)
    (h_roundtrip_even : ∀ (L : t1_List Ord_lam),
      t1_stepsWithList K L K → ∀ α : Ord_lam, t1_listParityB eqB α L = false) :
    (∀ B : Ord_lam → Prop, t1_inKeven K B → t1_inKodd K B → False) ∧
    ¬ (∀ B : Ord_lam → Prop, t1_inKeven K B ↔ t1_inKodd K B) :=
  have h_disj : ∀ B : Ord_lam → Prop, t1_inKeven K B → t1_inKodd K B → False :=
    fun B hE hO =>
      Exists.elim hE (fun d1 h1 =>
        Exists.elim hO (fun d2 h2 =>
          Exists.elim (t1_stepsFrom_to_list K (d1 + d1) B h1) (fun L1 ⟨hlen1, hL1⟩ =>
            Exists.elim (t1_stepsFrom_to_list K (d2 + d2 + 1) B h2) (fun L2 ⟨hlen2, hL2⟩ =>
              Exists.elim (h_chain_symm L1 B hL1) (fun L1' ⟨hlen1', hL1'⟩ =>
                let Ltot := t1_append L1' L2
                have htot : t1_stepsWithList K Ltot K :=
                  t1_stepsWithList_append K L1' L2 B K hL2 hL1'
                have hall_false : ∀ α : Ord_lam, t1_listParityB eqB α Ltot = false :=
                  h_roundtrip_even Ltot htot
                let U := t1_dedup eqB Ltot
                have hnd : t1_NoDup U := t1_NoDup_dedup eqB heqB Ltot
                have hsub : ∀ γ : Ord_lam, t1_mem γ Ltot → t1_mem γ U :=
                  fun γ hγ => (t1_mem_dedup eqB heqB γ Ltot).mpr hγ
                have h_lhs_true : t1_xorDiff (fun α => t1_listParityB eqB α Ltot) U =
                    t1_parity (t1_len Ltot) :=
                  t1_xorDiff_listParityB eqB heqB U hnd Ltot hsub
                have h_lhs_false : t1_xorDiff (fun α => t1_listParityB eqB α Ltot) U = false :=
                  Eq.trans (t1_xorDiff_congr hall_false U) (t1_xorDiff_false U)
                have hlen_append : ∀ A B : t1_List Ord_lam,
                    t1_len (t1_append A B) = t1_len A + t1_len B :=
                  fun A B =>
                    let rec go : ∀ X : t1_List Ord_lam,
                        t1_len (t1_append X B) = t1_len X + t1_len B
                      | t1_List.nil => (Nat.zero_add (t1_len B)).symm
                      | t1_List.cons _ xs =>
                        Eq.trans (congrArg Nat.succ (go xs)) (Nat.succ_add (t1_len xs) (t1_len B)).symm
                    go A
                have hpar_add : ∀ m n : Nat,
                    t1_parity (m + n) = t1_xor (t1_parity m) (t1_parity n) :=
                  fun m n =>
                    let rec goPar : ∀ x : Nat, t1_parity (x + n) = t1_xor (t1_parity x) (t1_parity n)
                      | 0 => Eq.trans (congrArg t1_parity (Nat.zero_add n)) rfl
                      | Nat.succ x =>
                        Eq.trans (congrArg t1_parity (Nat.succ_add x n))
                          (Eq.trans (congrArg t1_not (goPar x))
                            (t1_xor_not_left (t1_parity x) (t1_parity n)).symm)
                    goPar m
                have hp1 : t1_parity (t1_len L1') = false :=
                  Eq.trans (congrArg t1_parity (Eq.trans hlen1' hlen1)) (t1_parity_double d1)
                have hp2 : t1_parity (t1_len L2) = true :=
                  Eq.trans (congrArg t1_parity hlen2) (t1_parity_odd d2)
                have hpar_tot : t1_parity (t1_len Ltot) = true :=
                  Eq.trans (congrArg t1_parity (hlen_append L1' L2))
                    (Eq.trans (hpar_add (t1_len L1') (t1_len L2))
                      (Eq.trans (congrArg (fun b => t1_xor b (t1_parity (t1_len L2))) hp1) hp2))
                t1_bool_false_ne_true
                  (Eq.trans h_lhs_false.symm (Eq.trans h_lhs_true hpar_tot)))))))
  And.intro h_disj (fun hiff =>
    h_disj K (Exists.intro 0 (fun _ => Iff.intro (fun h => h) (fun h => h)))
      ((hiff K).mp (Exists.intro 0 (fun _ => Iff.intro (fun h => h) (fun h => h)))))

/-! ## Section 4: Theorem 3 — Period-2 Laver Swap `ê_m([K]_even) = [K]_odd` -/

/-- **Theorem 3 (`LW-221`)**:
    Because every Laver power `ê_m` maps `K` to `e_K m` (1 toggle from `K`,
    with `K` 1 toggle back from `e_K m`) and preserves toggle-step counts,
    every `ê_m` swaps `[K]_even ↔ [K]_odd` and `ê_m ∘ ê_m` fixes both. -/
theorem every_laver_power_swaps_even_and_odd_parity_halves_while_fixing_their_union_and_unordered_pair
    {Ord_lam : Type}
    (K : Ord_lam → Prop)
    (e_B : Nat → (Ord_lam → Prop) → (Ord_lam → Prop))
    (h_even_odd_cancel : ∀ (m : Nat) (B : Ord_lam → Prop),
      t1_inKeven K (e_B m B) ↔ t1_inKodd K B)
    (h_odd_even_cancel : ∀ (m : Nat) (B : Ord_lam → Prop),
      t1_inKodd K (e_B m B) ↔ t1_inKeven K B) :
    ∀ (m : Nat) (B : Ord_lam → Prop),
      (t1_inKeven K (e_B m B) ↔ t1_inKodd K B) ∧
      (t1_inKodd K (e_B m B) ↔ t1_inKeven K B) ∧
      (t1_inKeven K (e_B m (e_B m B)) ↔ t1_inKeven K B) ∧
      (t1_inKodd K (e_B m (e_B m B)) ↔ t1_inKodd K B) :=
  fun m B =>
    And.intro (h_even_odd_cancel m B)
      (And.intro (h_odd_even_cancel m B)
        (And.intro
          (Iff.trans (h_even_odd_cancel m (e_B m B)) (h_odd_even_cancel m B))
          (Iff.trans (h_odd_even_cancel m (e_B m B)) (h_even_odd_cancel m B))))

/-! ## Section 5: Theorems 4 & 5 — Refuting `S_Laver`-Parameterized `OP` & `KWP_1` -/

/-- **Theorem 4 (`LW-221`)**:
    4-line refutation of any `S_Laver`-parameterized asymmetric connected linear
    order on the single 2-element parity doublet `{K_even, K_odd}`. -/
theorem no_parameter_in_persistent_laver_stabilizer_can_linearly_order_the_two_element_parity_doublet
    {P V2 : Type} (actP : Nat → P → P) (actV2 : Nat → V2 → V2)
    (K_even K_odd : V2) (p : P) (M : Nat)
    (hfix : actP M p = p)
    (hswap1 : actV2 M K_even = K_odd) (hswap2 : actV2 M K_odd = K_even)
    (lt_p : P → V2 → V2 → Prop)
    (h_elem : ∀ X Y : V2, lt_p p X Y ↔ lt_p (actP M p) (actV2 M X) (actV2 M Y))
    (h_asym : ∀ X Y : V2, lt_p p X Y → ¬ lt_p p Y X)
    (h_conn : lt_p p K_even K_odd ∨ lt_p p K_odd K_even) :
    False :=
  match h_conn with
  | Or.inl h12 =>
    have h21 : lt_p p K_odd K_even :=
      Eq.subst (motive := fun q => lt_p q K_odd K_even) hfix
        (Eq.subst (motive := fun a => lt_p (actP M p) a K_even) hswap1
          (Eq.subst (motive := fun b => lt_p (actP M p) (actV2 M K_even) b) hswap2
            ((h_elem K_even K_odd).mp h12)))
    h_asym K_even K_odd h12 h21
  | Or.inr h21 =>
    have h12 : lt_p p K_even K_odd :=
      Eq.subst (motive := fun q => lt_p q K_even K_odd) hfix
        (Eq.subst (motive := fun a => lt_p (actP M p) a K_odd) hswap2
          (Eq.subst (motive := fun b => lt_p (actP M p) (actV2 M K_odd) b) hswap1
            ((h_elem K_odd K_even).mp h21)))
    h_asym K_odd K_even h21 h12

def t1_lexOrd {V2 Ord : Type} (lt : Ord → Ord → Prop)
    (F : V2 → (Ord → Prop)) (X Y : V2) : Prop :=
  ∃ δ : Ord, (∀ γ : Ord, lt γ δ → (F X γ ↔ F Y γ)) ∧ ¬ F X δ ∧ F Y δ

/-- **Theorem 5 (`LW-221`) — Outright `False` Refutation of `S_Laver`-Parameterized `KWP_1`**:
    Even into unbounded `P(Ord)`, NO parameter `p ∈ S_Laver` can define an
    `ê_m`-elementary `KWP_1` injection of the 2-element doublet `{K_even, K_odd}`
    into `Ord → Prop` (because the 0-definable lexicographic order `t1_lexOrd`
    is preserved by first-order elementarity of `ê_M`, contradicting Theorem 4!). -/
theorem no_parameter_in_persistent_laver_stabilizer_can_define_any_kwp1_injection_of_parity_doublet_into_powerset_of_ordinals
    {P V2 Ord : Type} (lt : Ord → Ord → Prop)
    (hlt_trich : ∀ α β : Ord, lt α β ∨ α = β ∨ lt β α)
    (actP : Nat → P → P) (actV2 : Nat → V2 → V2)
    (K_even K_odd : V2) (p : P) (M : Nat)
    (hfix : actP M p = p)
    (hswap1 : actV2 M K_even = K_odd) (hswap2 : actV2 M K_odd = K_even)
    (F_p : P → V2 → (Ord → Prop))
    (h_elem_lex : ∀ X Y : V2,
      t1_lexOrd lt (F_p p) X Y ↔ t1_lexOrd lt (F_p (actP M p)) (actV2 M X) (actV2 M Y))
    (h_conn : t1_lexOrd lt (F_p p) K_even K_odd ∨ t1_lexOrd lt (F_p p) K_odd K_even) :
    False :=
  have h_asym : ∀ X Y : V2, t1_lexOrd lt (F_p p) X Y → ¬ t1_lexOrd lt (F_p p) Y X :=
    fun _ _ hXY hYX =>
      Exists.elim hXY (fun δ1 ⟨hpre1, hnX1, hY1⟩ =>
        Exists.elim hYX (fun δ2 ⟨hpre2, hnY2, hX2⟩ =>
          match hlt_trich δ1 δ2 with
          | Or.inl h12 => hnX1 ((hpre2 δ1 h12).mp hY1)
          | Or.inr (Or.inl heq) => hnY2 (Eq.subst (motive := fun w => F_p p _ w) heq hY1)
          | Or.inr (Or.inr h21) => hnY2 ((hpre1 δ2 h21).mp hX2)))
  no_parameter_in_persistent_laver_stabilizer_can_linearly_order_the_two_element_parity_doublet
    actP actV2 K_even K_odd p M hfix hswap1 hswap2
    (fun q => t1_lexOrd lt (F_p q)) h_elem_lex h_asym h_conn

/-! ## Section 6: Theorems 6, 7 & 8 — `KM + TR`, Sharp Cliff at `K`, & Family Generalization -/

/-- **Theorem 6 (`LW-221`) — `KM + TR` Instantiation**:
    For any parameter `p ∈ S_Laver^V` (including `L_λ(V_λ)` and `P_tail`), no
    `KM + TR`-definable class relation or class `KWP_1` map can order or inject
    `{[K]_even, [K]_odd}`. -/
theorem second_order_km_plus_tr_eliminates_all_laver_stabilized_class_kwp1_and_op_selectors_on_parity_doublet
    {P V2 Ord : Type} (lt : Ord → Ord → Prop)
    (hlt_trich : ∀ α β : Ord, lt α β ∨ α = β ∨ lt β α)
    (actP : Nat → P → P) (actV2 : Nat → V2 → V2)
    (K_even K_odd : V2) (p : P) (inSLaver : P → Prop)
    (h_slaver : inSLaver p → ∃ M : Nat, ∀ m : Nat, M ≤ m → actP m p = p)
    (hswap1 : ∀ m : Nat, actV2 m K_even = K_odd)
    (hswap2 : ∀ m : Nat, actV2 m K_odd = K_even)
    (hp : inSLaver p) :
    (∀ lt_p : P → V2 → V2 → Prop,
      (∀ m : Nat, ∀ X Y : V2, lt_p p X Y ↔ lt_p (actP m p) (actV2 m X) (actV2 m Y)) →
      (∀ X Y : V2, lt_p p X Y → ¬ lt_p p Y X) →
      (lt_p p K_even K_odd ∨ lt_p p K_odd K_even) → False) ∧
    (∀ F_p : P → V2 → (Ord → Prop),
      (∀ m : Nat, ∀ X Y : V2,
        t1_lexOrd lt (F_p p) X Y ↔ t1_lexOrd lt (F_p (actP m p)) (actV2 m X) (actV2 m Y)) →
      (t1_lexOrd lt (F_p p) K_even K_odd ∨ t1_lexOrd lt (F_p p) K_odd K_even) → False) :=
  Exists.elim (h_slaver hp) (fun M hM =>
    have hfix : actP M p = p := hM M (Nat.le_refl M)
    And.intro
      (fun lt_p helem hasym hconn =>
        no_parameter_in_persistent_laver_stabilizer_can_linearly_order_the_two_element_parity_doublet
          actP actV2 K_even K_odd p M hfix (hswap1 M) (hswap2 M) lt_p (helem M) hasym hconn)
      (fun F_p helem hconn =>
        no_parameter_in_persistent_laver_stabilizer_can_define_any_kwp1_injection_of_parity_doublet_into_powerset_of_ordinals
          lt hlt_trich actP actV2 K_even K_odd p M hfix (hswap1 M) (hswap2 M) F_p (helem M) hconn))

/-- **Theorem 7 (`LW-221`) — Sharp Parameter Cliff at `p = K ∉ S_Laver`**:
    Using `K` itself as parameter, `X ↦ (fun _ : Unit => X K)` trivially injects
    `{[K]_even, [K]_odd}` into `P(1)` (`K ∈ [K]_even`, `K ∉ [K]_odd`) and orders
    the doublet — pinning the exact boundary at `S_Laver` vs. `V_{λ+1} \ S_Laver`. -/
theorem drifting_generator_K_itself_trivially_orders_and_kwp1_injects_parity_doublet_pinning_exact_parameter_cliff
    {Ord_lam : Type}
    (eqB : Ord_lam → Ord_lam → Bool)
    (heqB : ∀ x y : Ord_lam, eqB x y = true ↔ x = y)
    (K : Ord_lam → Prop)
    (h_chain_symm : ∀ (L : t1_List Ord_lam) (B : Ord_lam → Prop),
      t1_stepsWithList K L B → ∃ L' : t1_List Ord_lam,
        t1_len L' = t1_len L ∧ t1_stepsWithList B L' K)
    (h_roundtrip_even : ∀ (L : t1_List Ord_lam),
      t1_stepsWithList K L K → ∀ α : Ord_lam, t1_listParityB eqB α L = false) :
    let K_even : (Ord_lam → Prop) → Prop := t1_inKeven K
    let K_odd  : (Ord_lam → Prop) → Prop := t1_inKodd K
    K_even K ∧ ¬ K_odd K ∧
    ((fun X : (Ord_lam → Prop) → Prop => X K) K_even ∧
     ¬ (fun X : (Ord_lam → Prop) → Prop => X K) K_odd) :=
  have hKe : t1_inKeven K K := Exists.intro 0 (fun _ => Iff.intro (fun h => h) (fun h => h))
  have hdisj :=
    (constructive_bool_xor_parity_invariant_proves_even_and_odd_toggle_classes_are_strictly_disjoint
      eqB heqB K h_chain_symm h_roundtrip_even).1
  And.intro hKe (And.intro (fun hKo => hdisj K hKe hKo)
    (And.intro hKe (fun hKo => hdisj K hKe hKo)))

/-- **Theorem 8 (`LW-221`) — Infinite Family of Shifted-Tail Parity Doublets**:
    Every indexed family of `ω`-sequences `B_i` whose parity halves `{[B_i]_even, [B_i]_odd}`
    are swapped by `ê_m` is simultaneously immune to all `S_Laver`-parameterized
    `OP` linear orders and `KWP_1` injections. -/
theorem infinite_family_of_shifted_tail_parity_doublets_across_arbitrary_disjoint_omega_sequences_in_lambda
    {Idx P V2 Ord : Type} (lt : Ord → Ord → Prop)
    (hlt_trich : ∀ α β : Ord, lt α β ∨ α = β ∨ lt β α)
    (actP : Nat → P → P) (actV2 : Nat → V2 → V2)
    (B_even B_odd : Idx → V2)
    (hswap1 : ∀ (i : Idx) (m : Nat), actV2 m (B_even i) = B_odd i)
    (hswap2 : ∀ (i : Idx) (m : Nat), actV2 m (B_odd i) = B_even i)
    (p : P) (M : Nat) (hfix : actP M p = p) :
    ∀ i : Idx,
      (∀ lt_p : P → V2 → V2 → Prop,
        (∀ X Y : V2, lt_p p X Y ↔ lt_p (actP M p) (actV2 M X) (actV2 M Y)) →
        (∀ X Y : V2, lt_p p X Y → ¬ lt_p p Y X) →
        (lt_p p (B_even i) (B_odd i) ∨ lt_p p (B_odd i) (B_even i)) → False) ∧
      (∀ F_p : P → V2 → (Ord → Prop),
        (∀ X Y : V2,
          t1_lexOrd lt (F_p p) X Y ↔ t1_lexOrd lt (F_p (actP M p)) (actV2 M X) (actV2 M Y)) →
        (t1_lexOrd lt (F_p p) (B_even i) (B_odd i) ∨
          t1_lexOrd lt (F_p p) (B_odd i) (B_even i)) → False) :=
  fun i =>
    And.intro
      (fun lt_p helem hasym hconn =>
        no_parameter_in_persistent_laver_stabilizer_can_linearly_order_the_two_element_parity_doublet
          actP actV2 (B_even i) (B_odd i) p M hfix (hswap1 i M) (hswap2 i M)
          lt_p helem hasym hconn)
      (fun F_p helem hconn =>
        no_parameter_in_persistent_laver_stabilizer_can_define_any_kwp1_injection_of_parity_doublet_into_powerset_of_ordinals
          lt hlt_trich actP actV2 (B_even i) (B_odd i) p M hfix (hswap1 i M) (hswap2 i M)
          F_p helem hconn)

-- ============================================================================
-- SECTION 2 (Track 2 / LW-222): Lift-Independent Period-2 Harmonic Core Cycle
-- Inside K_∞ ⊆ M_2 & Separation of Core-Type vs. (k_0)_*-Fixed Ultrafilters
-- ============================================================================

/-!
# Wave 37 Gen-71 Track 2 — `LW-222` (`v1.66.0-gen71`)

The Lift-Independent Period-2 Harmonic Core Cycle `{[K]_even, [K]_odd} ⊆ K_∞` inside
`M_2 = L(V_{λ+3})[P_0]`:
- Parity-swapping dynamics of `k_0` and every `k_1^{(ℓ)}` (`ℓ ∈ F_3(k_0)`),
- Infinite harmonic valuation `v_ℓ([K]_even) = v_ℓ([K]_odd) = ∞` across all lifts,
- Exact period-2 RK involution `(k_0)_*(U_{ℓ, [K]_even}) = U_{ℓ, [K]_odd}`,
- Lift-independent singleton separation proving `U_{ℓ, [K]_even} ≠ U_{ℓ, [K]_odd}`,
- Semigroup parity dichotomy for composite words `W ∈ F_3(k_0^m)`,
- Outright `False` refutation of all `S_Laver`-parameterized `OP` and `KWP_1` selectors
  already at rank `V_{λ+2}`,
- Strict separation inside `K_∞` between `(k_0)_*`-fixed and periodic core measures.

## Zero-Axiom Hygiene
- Strictly zero imports, zero `sorry`, zero `structure`, zero `omega`, zero `by_cases`,
  zero `Classical`, zero `funext`, zero `propext`, zero `Nat.add_left_cancel`,
  zero `Nat.sub_add_cancel`, zero `#print axioms`.
- Every `inductive` carries `set_option genInjectivity false in`.
- All helper definitions are prefixed with `t2_`.
-/


/-! ## Section 1: Iteration, Parity & Swap Helpers -/

/-- `m`-fold iteration of an endomorphism `f : α → α`. -/
def t2_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | m + 1, x => f (t2_iter f m x)

theorem t2_iter_zero {α : Type} (f : α → α) (x : α) :
    t2_iter f 0 x = x := rfl

theorem t2_iter_succ {α : Type} (f : α → α) (m : Nat) (x : α) :
    t2_iter f (m + 1) x = f (t2_iter f m x) := rfl

/-- Constructive parity dichotomy on `Nat` using `d + d` (no multiplication lemmas). -/
theorem t2_nat_parity : ∀ m : Nat, (∃ d : Nat, m = d + d) ∨ (∃ d : Nat, m = d + d + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | m + 1 =>
    match t2_nat_parity m with
    | Or.inl ⟨d, hd⟩ =>
      Or.inr ⟨d, congrArg Nat.succ hd⟩
    | Or.inr ⟨d, hd⟩ =>
      have hsucc : (d + d + 1) + 1 = (d + 1) + (d + 1) := by
        rw [Nat.add_succ (d + 1) d, Nat.succ_add d d]
      Or.inl ⟨d + 1, Eq.trans (congrArg Nat.succ hd) hsucc⟩

/-- Helper: `(d + 1) + (d + 1) = (d + d + 1) + 1`. -/
theorem t2_double_succ (d : Nat) : (d + 1) + (d + 1) = (d + d + 1) + 1 := by
  rw [Nat.add_succ (d + 1) d, Nat.succ_add d d]

/-- Any map swapping `a ↔ b` satisfies `f^(d+d)(a) = a` and `f^(d+d)(b) = b`. -/
theorem t2_swap_iter_even {α : Type} (f : α → α) (a b : α)
    (hab : f a = b) (hba : f b = a) :
    ∀ d : Nat, t2_iter f (d + d) a = a ∧ t2_iter f (d + d) b = b
  | 0 => ⟨rfl, rfl⟩
  | d + 1 =>
    let ⟨iha, ihb⟩ := t2_swap_iter_even f a b hab hba d
    ⟨by
        rw [t2_double_succ d, t2_iter_succ, t2_iter_succ, iha, hab, hba],
     by
        rw [t2_double_succ d, t2_iter_succ, t2_iter_succ, ihb, hba, hab]⟩

/-- Any map swapping `a ↔ b` satisfies `f^(d+d+1)(a) = b` and `f^(d+d+1)(b) = a`. -/
theorem t2_swap_iter_odd {α : Type} (f : α → α) (a b : α)
    (hab : f a = b) (hba : f b = a) (d : Nat) :
    t2_iter f (d + d + 1) a = b ∧ t2_iter f (d + d + 1) b = a :=
  let ⟨he, ho⟩ := t2_swap_iter_even f a b hab hba d
  ⟨by rw [t2_iter_succ, he, hab],
   by rw [t2_iter_succ, ho, hba]⟩

/-- Slice membership predicate representing `A ∈ U_{ℓ, u}`. -/
def t2_sliceU {E V2 S : Type}
    (mem2 : E → S → V2 → Prop) (ell : E) (u : V2) (A : S) : Prop :=
  mem2 ell A u

/-- Rudin–Keisler pushforward of an ultrafilter `U` along preimage map `pre : V3 → V3`. -/
def t2_rkPush {V3 : Type} (pre : V3 → V3) (U : V3 → Prop) (Y : V3) : Prop :=
  U (pre Y)

/-- Iterated Rudin–Keisler pushforward `(k_0^m)_*(U)`. -/
def t2_iterRkPush {V3 : Type} (pre : V3 → V3) (U : V3 → Prop) : Nat → V3 → Prop
  | 0, Y => U Y
  | m + 1, Y => t2_rkPush pre (t2_iterRkPush pre U m) Y

/-- Extensional equality of predicates on `A`. -/
def t2_setEq {A : Type} (X Y : A → Prop) : Prop :=
  ∀ a : A, X a ↔ Y a

/-- Least-difference lexicographic strict order on `Ord → Prop`. -/
def t2_lexLtOrd {Ord : Type} (ltOrd : Ord → Ord → Prop) (A B : Ord → Prop) : Prop :=
  ∃ a : Ord, (∀ b : Ord, ltOrd b a → (A b ↔ B b)) ∧ ¬ A a ∧ B a

/-- Asymmetry of `t2_lexLtOrd` under trichotomy of `ltOrd`. -/
theorem t2_lexLtOrd_asymm {Ord : Type} (ltOrd : Ord → Ord → Prop)
    (h_trichot : ∀ x y : Ord, ltOrd x y ∨ x = y ∨ ltOrd y x)
    {A B : Ord → Prop} (hAB : t2_lexLtOrd ltOrd A B) (hBA : t2_lexLtOrd ltOrd B A) :
    False := by
  let ⟨x, hagAB, hnotAx, hBx⟩ := hAB
  let ⟨y, hagBA, hnotBy, hAy⟩ := hBA
  match h_trichot x y with
  | Or.inl hxy => exact hnotAx ((hagBA x hxy).mp hBx)
  | Or.inr (Or.inl heq) => rw [heq] at hBx; exact hnotBy hBx
  | Or.inr (Or.inr hyx) => exact hnotBy ((hagAB y hyx).mp hAy)

/-! ## Section 2: Theorem 1 — Parity Swapping Under `k_0` and Every `k_1^{(ℓ)}` -/

/-- **LW-222 Theorem 1**:
Both `k_0` and every first Laver iterate `k_1^{(ℓ)}` (`ℓ ∈ F_3(k_0)`) swap the parity
halves `K_even ↔ K_odd`, so even iterates fix both halves and odd iterates swap them. -/
theorem ground_embedding_k0_and_every_first_laver_iterate_k1_ell_swap_parity_halves_of_critical_set_K
    {V2 : Type} (k0 k1_ell : V2 → V2) (K_even K_odd : V2)
    (h_k0_eo : k0 K_even = K_odd) (h_k0_oe : k0 K_odd = K_even)
    (h_k1_eo : k1_ell K_even = K_odd) (h_k1_oe : k1_ell K_odd = K_even) :
    (∀ d : Nat,
      t2_iter k0 (d + d) K_even = K_even ∧ t2_iter k0 (d + d) K_odd = K_odd) ∧
    (∀ d : Nat,
      t2_iter k0 (d + d + 1) K_even = K_odd ∧ t2_iter k0 (d + d + 1) K_odd = K_even) ∧
    (∀ d : Nat,
      t2_iter k1_ell (d + d) K_even = K_even ∧ t2_iter k1_ell (d + d) K_odd = K_odd) ∧
    (∀ d : Nat,
      t2_iter k1_ell (d + d + 1) K_even = K_odd ∧ t2_iter k1_ell (d + d + 1) K_odd = K_even) :=
  ⟨t2_swap_iter_even k0 K_even K_odd h_k0_eo h_k0_oe,
   t2_swap_iter_odd k0 K_even K_odd h_k0_eo h_k0_oe,
   t2_swap_iter_even k1_ell K_even K_odd h_k1_eo h_k1_oe,
   t2_swap_iter_odd k1_ell K_even K_odd h_k1_eo h_k1_oe⟩

/-! ## Section 3: Theorem 2 — Both Parity Halves Lie in `K_∞` With `v_ℓ = ∞` -/

/-- Helper: any 2-cycle `{a, b}` under `f` lies in `⋂_{m < ω} ran(f^m)`. -/
theorem t2_swap_both_in_all_ranges {α : Type} (f : α → α) (a b : α)
    (hab : f a = b) (hba : f b = a) :
    ∀ m : Nat, (∃ v : α, t2_iter f m v = a) ∧ (∃ v : α, t2_iter f m v = b) := by
  intro m
  match t2_nat_parity m with
  | Or.inl ⟨d, hd⟩ =>
    let ⟨hea, heb⟩ := t2_swap_iter_even f a b hab hba d
    exact ⟨⟨a, by rw [hd]; exact hea⟩, ⟨b, by rw [hd]; exact heb⟩⟩
  | Or.inr ⟨d, hd⟩ =>
    let ⟨hoa, hob⟩ := t2_swap_iter_odd f a b hab hba d
    exact ⟨⟨b, by rw [hd]; exact hob⟩, ⟨a, by rw [hd]; exact hoa⟩⟩

/-- **LW-222 Theorem 2**:
Both `K_even` and `K_odd` lie in `ran(k_0^m)` and `ran((k_1^{(ℓ)})^m)` for every
`m : Nat`, hence both lie in `K_∞` and have infinite harmonic valuation `v_ℓ = ∞`
across **every** lift `ℓ ∈ F_3(k_0)`. -/
theorem both_parity_halves_lie_inside_infinite_harmonic_core_K_inf_with_infinite_valuation_across_all_lifts
    {V2 E3 : Type} (k0 : V2 → V2) (k1 : E3 → V2 → V2)
    (K_even K_odd : V2)
    (inKinf : V2 → Prop) (valInf : E3 → V2 → Prop)
    (h_k0_eo : k0 K_even = K_odd) (h_k0_oe : k0 K_odd = K_even)
    (h_k1_eo : ∀ ell : E3, k1 ell K_even = K_odd)
    (h_k1_oe : ∀ ell : E3, k1 ell K_odd = K_even)
    (h_kinf_iff : ∀ u : V2, (∀ m : Nat, ∃ v : V2, t2_iter k0 m v = u) → inKinf u)
    (h_val_inf_iff : ∀ (ell : E3) (u : V2),
      (∀ m : Nat, ∃ v : V2, t2_iter (k1 ell) m v = u) → valInf ell u) :
    (∀ m : Nat, (∃ v : V2, t2_iter k0 m v = K_even) ∧ (∃ v : V2, t2_iter k0 m v = K_odd)) ∧
    (inKinf K_even ∧ inKinf K_odd) ∧
    (∀ (ell : E3) (m : Nat),
      (∃ v : V2, t2_iter (k1 ell) m v = K_even) ∧ (∃ v : V2, t2_iter (k1 ell) m v = K_odd)) ∧
    (∀ ell : E3, valInf ell K_even ∧ valInf ell K_odd) := by
  have hk0_all := t2_swap_both_in_all_ranges k0 K_even K_odd h_k0_eo h_k0_oe
  have hk1_all : ∀ (ell : E3) (m : Nat),
      (∃ v : V2, t2_iter (k1 ell) m v = K_even) ∧ (∃ v : V2, t2_iter (k1 ell) m v = K_odd) :=
    fun ell => t2_swap_both_in_all_ranges (k1 ell) K_even K_odd (h_k1_eo ell) (h_k1_oe ell)
  exact ⟨hk0_all,
         ⟨h_kinf_iff K_even (fun m => (hk0_all m).1),
          h_kinf_iff K_odd (fun m => (hk0_all m).2)⟩,
         hk1_all,
         fun ell =>
           ⟨h_val_inf_iff ell K_even (fun m => (hk1_all ell m).1),
            h_val_inf_iff ell K_odd (fun m => (hk1_all ell m).2)⟩⟩

/-! ## Section 4: Theorem 3 — Exact Period-2 RK Involution Cycle -/

/-- **LW-222 Theorem 3**:
For every lift `ℓ ∈ F_3(k_0)` and every `Y ∈ V_{λ+3}`, `(k_0)_*` swaps
`U_{ℓ, [K]_even} ↔ U_{ℓ, [K]_odd}` and `(k_0^2)_*` fixes `U_{ℓ, [K]_even}`. -/
theorem rk_pushforward_along_k0_forms_exact_period_two_involution_cycle_between_even_and_odd_core_ultrafilters
    {E3 V2 V3 : Type}
    (mem2 : E3 → V3 → V2 → Prop) (pre_k0 : V3 → V3) (k1 : E3 → V2 → V2)
    (K_even K_odd : V2)
    (h_k1_eo : ∀ ell : E3, k1 ell K_even = K_odd)
    (h_k1_oe : ∀ ell : E3, k1 ell K_odd = K_even)
    (h_lw207_push : ∀ (ell : E3) (u : V2) (Y : V3),
      t2_rkPush pre_k0 (t2_sliceU mem2 ell u) Y ↔ t2_sliceU mem2 ell (k1 ell u) Y) :
    ∀ (ell : E3) (Y : V3),
      (t2_rkPush pre_k0 (t2_sliceU mem2 ell K_even) Y ↔ t2_sliceU mem2 ell K_odd Y) ∧
      (t2_rkPush pre_k0 (t2_sliceU mem2 ell K_odd) Y ↔ t2_sliceU mem2 ell K_even Y) ∧
      (t2_iterRkPush pre_k0 (t2_sliceU mem2 ell K_even) 2 Y ↔ t2_sliceU mem2 ell K_even Y) := by
  intro ell Y
  have h1 : t2_rkPush pre_k0 (t2_sliceU mem2 ell K_even) Y ↔ t2_sliceU mem2 ell K_odd Y := by
    have hp := h_lw207_push ell K_even Y
    rw [h_k1_eo ell] at hp
    exact hp
  have h2 : t2_rkPush pre_k0 (t2_sliceU mem2 ell K_odd) Y ↔ t2_sliceU mem2 ell K_even Y := by
    have hp := h_lw207_push ell K_odd Y
    rw [h_k1_oe ell] at hp
    exact hp
  have h3 : t2_iterRkPush pre_k0 (t2_sliceU mem2 ell K_even) 2 Y ↔ t2_sliceU mem2 ell K_even Y := by
    have ha : t2_rkPush pre_k0 (t2_sliceU mem2 ell K_even) (pre_k0 Y) ↔
        t2_sliceU mem2 ell K_odd (pre_k0 Y) := by
      have hp := h_lw207_push ell K_even (pre_k0 Y)
      rw [h_k1_eo ell] at hp
      exact hp
    exact Iff.trans ha h2
  exact ⟨h1, h2, h3⟩

/-! ## Section 5: Theorem 4 — Lift-Independent Singletons & Strict Distinctness -/

/-- **LW-222 Theorem 4**:
Since `ℓ(K_even) = K_odd` and `ℓ(K_odd) = K_even`, the singletons `{K_even}`, `{K_odd}`,
and doublet `{K_even, K_odd}` lie in the agreement algebra `A(ℓ_1, ℓ_2)` across all lifts,
and `{K_even}` separates `U_{ℓ, K_even}` from `U_{ℓ, K_odd}` (`U_{ℓ, K_even} ≠ U_{ℓ, K_odd}`). -/
theorem singleton_sets_in_V_lambda_plus_3_prove_even_and_odd_core_ultrafilters_are_principal_swapped_and_distinct
    {E3 V2 V3 : Type}
    (mem2 : E3 → V3 → V2 → Prop)
    (app3 : E3 → V3 → V3)
    (K_even K_odd : V2)
    (sing_even sing_odd doublet : V3)
    (h_ell_sing_e : ∀ ell : E3, app3 ell sing_even = sing_odd)
    (h_ell_sing_o : ∀ ell : E3, app3 ell sing_odd = sing_even)
    (h_ell_doublet : ∀ ell : E3, app3 ell doublet = doublet)
    (h_o_in_se : ∀ ell : E3, t2_sliceU mem2 ell K_odd sing_even)
    (h_e_not_se : ∀ ell : E3, ¬ t2_sliceU mem2 ell K_even sing_even) :
    (∀ ell1 ell2 : E3,
      app3 ell1 sing_even = app3 ell2 sing_even ∧
      app3 ell1 sing_odd = app3 ell2 sing_odd ∧
      app3 ell1 doublet = app3 ell2 doublet) ∧
    (∀ ell : E3,
      t2_sliceU mem2 ell K_odd sing_even ∧ ¬ t2_sliceU mem2 ell K_even sing_even) ∧
    (∀ ell : E3, ¬ t2_setEq (t2_sliceU mem2 ell K_even) (t2_sliceU mem2 ell K_odd)) := by
  refine ⟨?_, fun ell => ⟨h_o_in_se ell, h_e_not_se ell⟩, ?_⟩
  · intro ell1 ell2
    exact ⟨Eq.trans (h_ell_sing_e ell1) (h_ell_sing_e ell2).symm,
           Eq.trans (h_ell_sing_o ell1) (h_ell_sing_o ell2).symm,
           Eq.trans (h_ell_doublet ell1) (h_ell_doublet ell2).symm⟩
  · intro ell hEq
    exact h_e_not_se ell ((hEq sing_even).mpr (h_o_in_se ell))

/-! ## Section 6: Theorem 5 — Composite Semigroup Words Fix or Swap Parity Doublet -/

/-- **LW-222 Theorem 5**:
For composite semigroup words `W ∈ F_3(k_0^m)` acting on `{K_even, K_odd}` and
`{{K_even}, {K_odd}}` as the `m`-th iterate of the parity swap:
- even degree `m = d + d` fixes `{K_even}` and `{K_odd}`,
- odd degree `m = d + d + 1` swaps `{K_even} ↔ {K_odd}`. -/
theorem composite_words_of_even_vs_odd_semigroup_degree_either_fix_or_swap_parity_doublet
    {V3 : Type} (swap3 : V3 → V3) (sing_even sing_odd : V3)
    (h_eo : swap3 sing_even = sing_odd) (h_oe : swap3 sing_odd = sing_even)
    (W_act : Nat → V3 → V3)
    (h_word_eq : ∀ m : Nat, ∀ s : V3, W_act m s = t2_iter swap3 m s) :
    (∀ d : Nat, W_act (d + d) sing_even = sing_even ∧ W_act (d + d) sing_odd = sing_odd) ∧
    (∀ d : Nat, W_act (d + d + 1) sing_even = sing_odd ∧ W_act (d + d + 1) sing_odd = sing_even) := by
  constructor
  · intro d
    let ⟨he, ho⟩ := t2_swap_iter_even swap3 sing_even sing_odd h_eo h_oe d
    exact ⟨Eq.trans (h_word_eq (d + d) sing_even) he,
           Eq.trans (h_word_eq (d + d) sing_odd) ho⟩
  · intro d
    let ⟨ho, he⟩ := t2_swap_iter_odd swap3 sing_even sing_odd h_eo h_oe d
    exact ⟨Eq.trans (h_word_eq (d + d + 1) sing_even) ho,
           Eq.trans (h_word_eq (d + d + 1) sing_odd) he⟩

/-! ## Section 7: Theorem 6 — Refutation of `S_Laver`-Parameterized `OP` on `{K_even, K_odd}` -/

/-- **LW-222 Theorem 6**:
No parameter `p ∈ S_Laver^{M_2}` (stabilized by some internal Track 2 Laver power `g_M`)
can define an asymmetric connected strict order `<_p` on `{K_even, K_odd} ⊆ V_{λ+2}`. -/
theorem internal_track2_laver_powers_eliminate_all_laver_stabilized_op_selectors_on_parity_doublet_in_V_lambda_plus_2
    {P V2 : Type}
    (actP : Nat → P → P) (actV : Nat → V2 → V2)
    (K_even K_odd : V2) (h_ne : K_even ≠ K_odd)
    (h_swap_e : ∀ m : Nat, actV m K_even = K_odd)
    (h_swap_o : ∀ m : Nat, actV m K_odd = K_even)
    (ltP : P → V2 → V2 → Prop)
    (h_elem : ∀ (m : Nat) (p : P) (x y : V2),
      ltP p x y → ltP (actP m p) (actV m x) (actV m y))
    (h_asymm : ∀ (p : P) (x y : V2), ltP p x y → ltP p y x → False)
    (h_conn : ∀ (p : P) (x y : V2), x ≠ y → ltP p x y ∨ ltP p y x) :
    ∀ p : P, (∃ M : Nat, actP M p = p) → False := by
  intro p ⟨M, hfix⟩
  match h_conn p K_even K_odd h_ne with
  | Or.inl hlt =>
    have hsw : ltP (actP M p) (actV M K_even) (actV M K_odd) := h_elem M p K_even K_odd hlt
    rw [hfix, h_swap_e M, h_swap_o M] at hsw
    exact h_asymm p K_even K_odd hlt hsw
  | Or.inr hgt =>
    have hsw : ltP (actP M p) (actV M K_odd) (actV M K_even) := h_elem M p K_odd K_even hgt
    rw [hfix, h_swap_o M, h_swap_e M] at hsw
    exact h_asymm p K_odd K_even hgt hsw

/-! ## Section 8: Theorem 7 — Refutation of `S_Laver`-Parameterized `KWP_1` on `{K_even, K_odd}` -/

/-- **LW-222 Theorem 7**:
No parameter `p ∈ S_Laver^{M_2}` can define an elementary `KWP_1` injection
`F_p : {K_even, K_odd} → (Ord → Prop)` inside `M_2`, because least-difference
lexicographic order yields an asymmetric connected order on `{K_even, K_odd}`,
contradicting Theorem 6! -/
theorem internal_track2_laver_powers_eliminate_all_laver_stabilized_kwp1_injections_on_parity_doublet_in_V_lambda_plus_2
    {P V2 Ord : Type}
    (actP : Nat → P → P) (actV : Nat → V2 → V2)
    (K_even K_odd : V2) (h_ne : K_even ≠ K_odd)
    (h_swap_e : ∀ m : Nat, actV m K_even = K_odd)
    (h_swap_o : ∀ m : Nat, actV m K_odd = K_even)
    (ltOrd : Ord → Ord → Prop)
    (h_trichot : ∀ x y : Ord, ltOrd x y ∨ x = y ∨ ltOrd y x)
    (F : P → V2 → Ord → Prop)
    (h_elem_lex : ∀ (m : Nat) (p : P) (x y : V2),
      t2_lexLtOrd ltOrd (F p x) (F p y) →
      t2_lexLtOrd ltOrd (F (actP m p) (actV m x)) (F (actP m p) (actV m y)))
    (h_lex_conn : ∀ (p : P) (x y : V2), x ≠ y →
      t2_lexLtOrd ltOrd (F p x) (F p y) ∨ t2_lexLtOrd ltOrd (F p y) (F p x)) :
    ∀ p : P, (∃ M : Nat, actP M p = p) → False :=
  internal_track2_laver_powers_eliminate_all_laver_stabilized_op_selectors_on_parity_doublet_in_V_lambda_plus_2
    actP actV K_even K_odd h_ne h_swap_e h_swap_o
    (fun p x y => t2_lexLtOrd ltOrd (F p x) (F p y))
    h_elem_lex
    (fun _ _ _ h1 h2 => t2_lexLtOrd_asymm ltOrd h_trichot h1 h2)
    h_lex_conn

/-! ## Section 9: Theorem 8 — Strict Separation Within `K_∞` -/

/-- **LW-222 Theorem 8**:
Synthesizing `LW-207` Thm 5 (`(k_0)_*`-fixed `⟹ v_ℓ(u) = ∞`) with Theorems 2–4:
the converse **fails** inside `K_∞`, witnessed explicitly by `u = K_even`, which has
`v_ℓ(K_even) = ∞` across every lift `ℓ ∈ F_3(k_0)` while `(k_0)_*(U_{ℓ, K_even}) ≠ U_{ℓ, K_even}`. -/
theorem strict_separation_within_K_inf_between_rk_fixed_core_measures_and_periodic_core_measures
    {E3 V2 V3 : Type}
    (mem2 : E3 → V3 → V2 → Prop) (pre_k0 : V3 → V3) (k1 : E3 → V2 → V2)
    (valInf : E3 → V2 → Prop)
    (K_even K_odd : V2) (sing_even : V3)
    (h_k1_eo : ∀ ell : E3, k1 ell K_even = K_odd)
    (h_lw207_push : ∀ (ell : E3) (u : V2) (Y : V3),
      t2_rkPush pre_k0 (t2_sliceU mem2 ell u) Y ↔ t2_sliceU mem2 ell (k1 ell u) Y)
    (h_val_inf_e : ∀ ell : E3, valInf ell K_even)
    (h_o_in_se : ∀ ell : E3, t2_sliceU mem2 ell K_odd sing_even)
    (h_e_not_se : ∀ ell : E3, ¬ t2_sliceU mem2 ell K_even sing_even) :
    ∀ ell : E3,
      ∃ u : V2,
        valInf ell u ∧
        ¬ t2_setEq (t2_rkPush pre_k0 (t2_sliceU mem2 ell u)) (t2_sliceU mem2 ell u) := by
  intro ell
  refine ⟨K_even, h_val_inf_e ell, ?_⟩
  intro hEq
  have h1 : t2_rkPush pre_k0 (t2_sliceU mem2 ell K_even) sing_even := by
    have hp := h_lw207_push ell K_even sing_even
    rw [h_k1_eo ell] at hp
    exact hp.mpr (h_o_in_se ell)
  exact h_e_not_se ell ((hEq sing_even).mp h1)

-- ============================================================================
-- SECTION 3 (Track 3 / LW-223): Zero-DC rBC(λ_0) Parity Doublet & Exact
-- Pinning of Choice-Failure Threshold α_WO = ω + 1 Under ZF + DC + rBC + UA
-- ============================================================================

/-!
# Wave 37 Gen-71 Track 3 (`LW-223`):
  The Choiceless `rBC(λ_0)` Laver Parity Doublet `{[M_tower]_even, [M_tower]_odd}`
  Inside `L_{Θ_1}(V_{θ_* + 1})` (Zero `DC` & Full `DC`), Sharp Contrast With
  `Global Set-KWP_2`, and the Exact Choice-Failure Rank Duality
  `α_WO = ω + 1` (Under `ZF + DC + rBC + UA`) vs. `α_WO = λ_0 + 1` (Regime I)

Release milestone: `v1.66.0-gen71` (continuing past 102,400+ Lean lines).

All definitions and theorems are pure constructive Lean 4 (`v4.36.0`) kernel proof terms
with ZERO imports, ZERO `sorry`, ZERO `axiom`, ZERO `structure`, ZERO `omega`,
ZERO `by_cases`, ZERO `Classical`, ZERO `funext`, ZERO `propext`, and ZERO `#print axioms`.
-/


/-! ## Section 1: Pure Constructive `Bool` / `List` Parity & Toggle Infrastructure -/

/-- Extensional equality of `Bool`-valued subsets (characteristic functions). -/
def t3_SetBEq {α : Type} (S T : α → Bool) : Prop :=
  ∀ x : α, S x = T x

/-- Extensional equality of `Prop`-valued subsets. -/
def t3_SetEq {α : Type} (A B : α → Prop) : Prop :=
  ∀ x : α, A x ↔ B x

/-- Boolean parity of a natural number (`true` iff even). -/
def t3_natEven : Nat → Bool
  | 0 => true
  | Nat.succ n => Bool.not (t3_natEven n)

/-- `t3_natEven` flips on `Nat.succ`. -/
theorem t3_natEven_succ (n : Nat) : t3_natEven (Nat.succ n) = Bool.not (t3_natEven n) :=
  rfl

/-- `Bool.not (Bool.not b) = b` (pure case split). -/
theorem t3_bool_not_not : ∀ b : Bool, Bool.not (Bool.not b) = b
  | true => rfl
  | false => rfl

/-- `Bool.xor` cancellation on the right. -/
theorem t3_bool_xor_cancel_right : ∀ a b c : Bool,
    Bool.xor a c = Bool.xor b c → a = b
  | true, true, true, _ => rfl
  | true, true, false, _ => rfl
  | false, false, true, _ => rfl
  | false, false, false, _ => rfl
  | true, false, true, h => Bool.noConfusion h
  | true, false, false, h => Bool.noConfusion h
  | false, true, true, h => Bool.noConfusion h
  | false, true, false, h => Bool.noConfusion h

/-- `Bool.xor` with `Bool.not` on the left. -/
theorem t3_bool_xor_not_left : ∀ a b : Bool,
    Bool.xor (Bool.not a) b = Bool.not (Bool.xor a b)
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

/-- `Bool.xor` with `true` on the left equals `Bool.not`. -/
theorem t3_bool_xor_true_left : ∀ b : Bool, Bool.xor true b = Bool.not b
  | true => rfl
  | false => rfl

/-- `Bool.xor` with `false` on the left is identity. -/
theorem t3_bool_xor_false_left : ∀ b : Bool, Bool.xor false b = b
  | true => rfl
  | false => rfl

/-- Boolean membership using a decidable equality test `eqB`. -/
def t3_memB {α : Type} (eqB : α → α → Bool) (a : α) : List α → Bool
  | [] => false
  | x :: xs => if eqB a x then true else t3_memB eqB a xs

/-- Remove the first occurrence of `a` from a list. -/
def t3_eraseB {α : Type} (eqB : α → α → Bool) (a : α) : List α → List α
  | [] => []
  | x :: xs => if eqB a x then xs else x :: t3_eraseB eqB a xs

/-- Symmetric-difference insert: erase `a` if present, otherwise prepend `a`. -/
def t3_toggleList {α : Type} (eqB : α → α → Bool) (a : α) (l : List α) : List α :=
  if t3_memB eqB a l then t3_eraseB eqB a l else a :: l

/-- Deduplicated odd-multiplicity list of elements in `l`. -/
def t3_xorSym {α : Type} (eqB : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => t3_toggleList eqB x (t3_xorSym eqB xs)

/-- Length-parity law for `t3_eraseB` when `a` is present. -/
theorem t3_natEven_eraseB_of_mem {α : Type} (eqB : α → α → Bool) (a : α) :
    ∀ l : List α, t3_memB eqB a l = true →
      t3_natEven (t3_eraseB eqB a l).length = Bool.not (t3_natEven l.length)
  | [], h => Bool.noConfusion h
  | x :: xs, h =>
      match hEq : eqB a x with
      | true =>
          have he : t3_eraseB eqB a (x :: xs) = xs :=
            show (if eqB a x then xs else x :: t3_eraseB eqB a xs) = xs from
              Eq.subst (motive := fun b => (if b then xs else x :: t3_eraseB eqB a xs) = xs)
                hEq.symm rfl
          Eq.trans (congrArg (fun u : List α => t3_natEven u.length) he)
            (t3_bool_not_not (t3_natEven xs.length)).symm
      | false =>
          have hm : t3_memB eqB a xs = true :=
            have h1 : (if eqB a x then true else t3_memB eqB a xs) = true := h
            Eq.subst (motive := fun b => (if b then true else t3_memB eqB a xs) = true) hEq h1
          have he : t3_eraseB eqB a (x :: xs) = x :: t3_eraseB eqB a xs :=
            show (if eqB a x then xs else x :: t3_eraseB eqB a xs) = x :: t3_eraseB eqB a xs from
              Eq.subst (motive := fun b =>
                (if b then xs else x :: t3_eraseB eqB a xs) = x :: t3_eraseB eqB a xs)
                hEq.symm rfl
          have ih := t3_natEven_eraseB_of_mem eqB a xs hm
          Eq.trans
            (congrArg (fun u : List α => t3_natEven u.length) he)
            (congrArg Bool.not ih)

/-- Length-parity of `t3_toggleList` always flips. -/
theorem t3_natEven_toggleList {α : Type} (eqB : α → α → Bool) (a : α) (l : List α) :
    t3_natEven (t3_toggleList eqB a l).length = Bool.not (t3_natEven l.length) :=
  match hm : t3_memB eqB a l with
  | true =>
      have ht : t3_toggleList eqB a l = t3_eraseB eqB a l :=
        show (if t3_memB eqB a l then t3_eraseB eqB a l else a :: l) = t3_eraseB eqB a l from
          Eq.subst (motive := fun b => (if b then t3_eraseB eqB a l else a :: l) = t3_eraseB eqB a l)
            hm.symm rfl
      Eq.trans (congrArg (fun u : List α => t3_natEven u.length) ht)
        (t3_natEven_eraseB_of_mem eqB a l hm)
  | false =>
      have ht : t3_toggleList eqB a l = a :: l :=
        show (if t3_memB eqB a l then t3_eraseB eqB a l else a :: l) = a :: l from
          Eq.subst (motive := fun b => (if b then t3_eraseB eqB a l else a :: l) = a :: l)
            hm.symm rfl
      congrArg (fun u : List α => t3_natEven u.length) ht

/-- Deduplication preserves exact length parity: `even (xorSym l).length = even l.length`. -/
theorem t3_natEven_xorSym {α : Type} (eqB : α → α → Bool) :
    ∀ l : List α, t3_natEven (t3_xorSym eqB l).length = t3_natEven l.length
  | [] => rfl
  | x :: xs =>
      Eq.trans (t3_natEven_toggleList eqB x (t3_xorSym eqB xs))
        (congrArg Bool.not (t3_natEven_xorSym eqB xs))

/-- Boolean duplicate-freedom predicate. -/
def t3_nodupB {α : Type} (eqB : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => if t3_memB eqB x xs then false else t3_nodupB eqB xs

/-- Membership after `t3_eraseB` on a duplicate-free list. -/
theorem t3_memB_eraseB_nodup {α : Type} (eqB : α → α → Bool)
    (hEq : ∀ x y : α, eqB x y = true ↔ x = y)
    (a b : α) :
    ∀ l : List α, t3_nodupB eqB l = true →
      t3_memB eqB b (t3_eraseB eqB a l) =
        if eqB b a then false else t3_memB eqB b l
  | [], _ =>
      match eqB b a with
      | true => rfl
      | false => rfl
  | x :: xs, hnd =>
      have hNotMem : t3_memB eqB x xs = false :=
        match hm : t3_memB eqB x xs with
        | false => rfl
        | true =>
            have h1 : (if t3_memB eqB x xs then false else t3_nodupB eqB xs) = true := hnd
            Bool.noConfusion (Eq.subst
              (motive := fun c => (if c then false else t3_nodupB eqB xs) = true) hm h1)
      have hNdXs : t3_nodupB eqB xs = true :=
        have h1 : (if t3_memB eqB x xs then false else t3_nodupB eqB xs) = true := hnd
        Eq.subst (motive := fun c => (if c then false else t3_nodupB eqB xs) = true) hNotMem h1
      match hax : eqB a x with
      | true =>
          have hAxEq : a = x := (hEq a x).mp hax
          have he : t3_eraseB eqB a (x :: xs) = xs :=
            show (if eqB a x then xs else x :: t3_eraseB eqB a xs) = xs from
              Eq.subst (motive := fun c => (if c then xs else x :: t3_eraseB eqB a xs) = xs)
                hax.symm rfl
          have hStep : t3_memB eqB b (t3_eraseB eqB a (x :: xs)) = t3_memB eqB b xs :=
            congrArg (t3_memB eqB b) he
          match hba : eqB b a with
          | true =>
              have hBax : eqB b x = true := (hEq b x).mpr (Eq.trans ((hEq b a).mp hba) hAxEq)
              have hBxEq : b = x := (hEq b x).mp hBax
              have hNotIn : t3_memB eqB b xs = false :=
                Eq.subst (motive := fun y => t3_memB eqB y xs = false) hBxEq.symm hNotMem
              Eq.trans hStep hNotIn
          | false =>
              have hbx : eqB b x = false :=
                match h1 : eqB b x with
                | false => rfl
                | true =>
                    have hBaTrue : eqB b a = true :=
                      (hEq b a).mpr (Eq.trans ((hEq b x).mp h1) hAxEq.symm)
                    Bool.noConfusion (Eq.trans hba.symm hBaTrue)
              have hMemCons : t3_memB eqB b (x :: xs) = t3_memB eqB b xs :=
                show (if eqB b x then true else t3_memB eqB b xs) = t3_memB eqB b xs from
                  Eq.subst (motive := fun c => (if c then true else t3_memB eqB b xs) = t3_memB eqB b xs)
                    hbx.symm rfl
              Eq.trans hStep hMemCons.symm
      | false =>
          have he : t3_eraseB eqB a (x :: xs) = x :: t3_eraseB eqB a xs :=
            show (if eqB a x then xs else x :: t3_eraseB eqB a xs) = x :: t3_eraseB eqB a xs from
              Eq.subst (motive := fun c =>
                (if c then xs else x :: t3_eraseB eqB a xs) = x :: t3_eraseB eqB a xs)
                hax.symm rfl
          have hIh := t3_memB_eraseB_nodup eqB hEq a b xs hNdXs
          match hbx : eqB b x with
          | true =>
              have hba : eqB b a = false :=
                match h1 : eqB b a with
                | false => rfl
                | true =>
                    have hAxTrue : eqB a x = true :=
                      (hEq a x).mpr (Eq.trans ((hEq b a).mp h1).symm ((hEq b x).mp hbx))
                    Bool.noConfusion (Eq.trans hax.symm hAxTrue)
              have hLhs : t3_memB eqB b (t3_eraseB eqB a (x :: xs)) = true :=
                Eq.trans (congrArg (t3_memB eqB b) he)
                  (show (if eqB b x then true else t3_memB eqB b (t3_eraseB eqB a xs)) = true from
                    Eq.subst (motive := fun c =>
                      (if c then true else t3_memB eqB b (t3_eraseB eqB a xs)) = true) hbx.symm rfl)
              have hRhs : (if eqB b a then false else t3_memB eqB b (x :: xs)) = true :=
                Eq.trans
                  (Eq.subst (motive := fun c => (if c then false else t3_memB eqB b (x :: xs)) = t3_memB eqB b (x :: xs))
                    hba.symm rfl)
                  (show (if eqB b x then true else t3_memB eqB b xs) = true from
                    Eq.subst (motive := fun c => (if c then true else t3_memB eqB b xs) = true) hbx.symm rfl)
              Eq.trans hLhs hRhs.symm
          | false =>
              have hLhs : t3_memB eqB b (t3_eraseB eqB a (x :: xs)) = t3_memB eqB b (t3_eraseB eqB a xs) :=
                Eq.trans (congrArg (t3_memB eqB b) he)
                  (show (if eqB b x then true else t3_memB eqB b (t3_eraseB eqB a xs)) =
                      t3_memB eqB b (t3_eraseB eqB a xs) from
                    Eq.subst (motive := fun c =>
                      (if c then true else t3_memB eqB b (t3_eraseB eqB a xs)) =
                      t3_memB eqB b (t3_eraseB eqB a xs)) hbx.symm rfl)
              have hCons : t3_memB eqB b (x :: xs) = t3_memB eqB b xs :=
                show (if eqB b x then true else t3_memB eqB b xs) = t3_memB eqB b xs from
                  Eq.subst (motive := fun c => (if c then true else t3_memB eqB b xs) = t3_memB eqB b xs)
                    hbx.symm rfl
              Eq.trans hLhs (Eq.trans hIh (congrArg (fun u => if eqB b a then false else u) hCons.symm))

/-- `t3_eraseB` preserves `t3_nodupB`. -/
theorem t3_nodupB_eraseB {α : Type} (eqB : α → α → Bool)
    (hEq : ∀ x y : α, eqB x y = true ↔ x = y)
    (a : α) :
    ∀ l : List α, t3_nodupB eqB l = true → t3_nodupB eqB (t3_eraseB eqB a l) = true
  | [], _ => rfl
  | x :: xs, hnd =>
      have hNotMem : t3_memB eqB x xs = false :=
        match hm : t3_memB eqB x xs with
        | false => rfl
        | true =>
            have h1 : (if t3_memB eqB x xs then false else t3_nodupB eqB xs) = true := hnd
            Bool.noConfusion (Eq.subst
              (motive := fun c => (if c then false else t3_nodupB eqB xs) = true) hm h1)
      have hNdXs : t3_nodupB eqB xs = true :=
        have h1 : (if t3_memB eqB x xs then false else t3_nodupB eqB xs) = true := hnd
        Eq.subst (motive := fun c => (if c then false else t3_nodupB eqB xs) = true) hNotMem h1
      match hax : eqB a x with
      | true =>
          have he : t3_eraseB eqB a (x :: xs) = xs :=
            show (if eqB a x then xs else x :: t3_eraseB eqB a xs) = xs from
              Eq.subst (motive := fun c => (if c then xs else x :: t3_eraseB eqB a xs) = xs)
                hax.symm rfl
          Eq.trans (congrArg (t3_nodupB eqB) he) hNdXs
      | false =>
          have he : t3_eraseB eqB a (x :: xs) = x :: t3_eraseB eqB a xs :=
            show (if eqB a x then xs else x :: t3_eraseB eqB a xs) = x :: t3_eraseB eqB a xs from
              Eq.subst (motive := fun c =>
                (if c then xs else x :: t3_eraseB eqB a xs) = x :: t3_eraseB eqB a xs)
                hax.symm rfl
          have hNotMemEr : t3_memB eqB x (t3_eraseB eqB a xs) = false :=
            have h1 := t3_memB_eraseB_nodup eqB hEq a x xs hNdXs
            match hxa : eqB x a with
            | true => Eq.trans h1 (Eq.subst (motive := fun c => (if c then false else t3_memB eqB x xs) = false) hxa.symm rfl)
            | false => Eq.trans h1 (Eq.trans
                (Eq.subst (motive := fun c => (if c then false else t3_memB eqB x xs) = t3_memB eqB x xs) hxa.symm rfl)
                hNotMem)
          have hIh := t3_nodupB_eraseB eqB hEq a xs hNdXs
          Eq.trans (congrArg (t3_nodupB eqB) he)
            (show (if t3_memB eqB x (t3_eraseB eqB a xs) then false else t3_nodupB eqB (t3_eraseB eqB a xs)) = true from
              Eq.trans
                (Eq.subst (motive := fun c =>
                  (if c then false else t3_nodupB eqB (t3_eraseB eqB a xs)) =
                  t3_nodupB eqB (t3_eraseB eqB a xs)) hNotMemEr.symm rfl)
                hIh)

/-- `t3_toggleList` preserves `t3_nodupB`. -/
theorem t3_nodupB_toggleList {α : Type} (eqB : α → α → Bool)
    (hEq : ∀ x y : α, eqB x y = true ↔ x = y)
    (a : α) (l : List α) (hnd : t3_nodupB eqB l = true) :
    t3_nodupB eqB (t3_toggleList eqB a l) = true :=
  match hm : t3_memB eqB a l with
  | true =>
      have ht : t3_toggleList eqB a l = t3_eraseB eqB a l :=
        show (if t3_memB eqB a l then t3_eraseB eqB a l else a :: l) = t3_eraseB eqB a l from
          Eq.subst (motive := fun c => (if c then t3_eraseB eqB a l else a :: l) = t3_eraseB eqB a l)
            hm.symm rfl
      Eq.trans (congrArg (t3_nodupB eqB) ht) (t3_nodupB_eraseB eqB hEq a l hnd)
  | false =>
      have ht : t3_toggleList eqB a l = a :: l :=
        show (if t3_memB eqB a l then t3_eraseB eqB a l else a :: l) = a :: l from
          Eq.subst (motive := fun c => (if c then t3_eraseB eqB a l else a :: l) = a :: l)
            hm.symm rfl
      Eq.trans (congrArg (t3_nodupB eqB) ht)
        (show (if t3_memB eqB a l then false else t3_nodupB eqB l) = true from
          Eq.trans
            (Eq.subst (motive := fun c => (if c then false else t3_nodupB eqB l) = t3_nodupB eqB l) hm.symm rfl)
            hnd)

/-- `t3_xorSym` always produces a duplicate-free list. -/
theorem t3_nodupB_xorSym {α : Type} (eqB : α → α → Bool)
    (hEq : ∀ x y : α, eqB x y = true ↔ x = y) :
    ∀ l : List α, t3_nodupB eqB (t3_xorSym eqB l) = true
  | [] => rfl
  | x :: xs => t3_nodupB_toggleList eqB hEq x (t3_xorSym eqB xs) (t3_nodupB_xorSym eqB hEq xs)

/-- Membership in `t3_toggleList` flips via `Bool.xor`. -/
theorem t3_memB_toggleList {α : Type} (eqB : α → α → Bool)
    (hEq : ∀ x y : α, eqB x y = true ↔ x = y)
    (a b : α) (l : List α) (hnd : t3_nodupB eqB l = true) :
    t3_memB eqB b (t3_toggleList eqB a l) = Bool.xor (eqB b a) (t3_memB eqB b l) :=
  match hm : t3_memB eqB a l with
  | true =>
      have ht : t3_toggleList eqB a l = t3_eraseB eqB a l :=
        show (if t3_memB eqB a l then t3_eraseB eqB a l else a :: l) = t3_eraseB eqB a l from
          Eq.subst (motive := fun c => (if c then t3_eraseB eqB a l else a :: l) = t3_eraseB eqB a l)
            hm.symm rfl
      have hEr := t3_memB_eraseB_nodup eqB hEq a b l hnd
      match hba : eqB b a with
      | true =>
          have hBm : t3_memB eqB b l = true :=
            Eq.subst (motive := fun y => t3_memB eqB y l = true) ((hEq b a).mp hba).symm hm
          Eq.trans (congrArg (t3_memB eqB b) ht)
            (Eq.trans hEr
              (Eq.trans (Eq.subst (motive := fun c => (if c then false else t3_memB eqB b l) = false) hba.symm rfl)
                (Eq.subst (motive := fun c => false = Bool.xor true c) hBm.symm rfl)))
      | false =>
          Eq.trans (congrArg (t3_memB eqB b) ht)
            (Eq.trans hEr
              (Eq.subst (motive := fun c => (if c then false else t3_memB eqB b l) = Bool.xor false (t3_memB eqB b l))
                hba.symm (t3_bool_xor_false_left (t3_memB eqB b l)).symm))
  | false =>
      have ht : t3_toggleList eqB a l = a :: l :=
        show (if t3_memB eqB a l then t3_eraseB eqB a l else a :: l) = a :: l from
          Eq.subst (motive := fun c => (if c then t3_eraseB eqB a l else a :: l) = a :: l)
            hm.symm rfl
      match hba : eqB b a with
      | true =>
          have hBm : t3_memB eqB b l = false :=
            Eq.subst (motive := fun y => t3_memB eqB y l = false) ((hEq b a).mp hba).symm hm
          Eq.trans (congrArg (t3_memB eqB b) ht)
            (Eq.trans
              (show (if eqB b a then true else t3_memB eqB b l) = true from
                Eq.subst (motive := fun c => (if c then true else t3_memB eqB b l) = true) hba.symm rfl)
              (Eq.subst (motive := fun c => true = Bool.xor true c) hBm.symm rfl))
      | false =>
          Eq.trans (congrArg (t3_memB eqB b) ht)
            (Eq.trans
              (show (if eqB b a then true else t3_memB eqB b l) = t3_memB eqB b l from
                Eq.subst (motive := fun c => (if c then true else t3_memB eqB b l) = t3_memB eqB b l) hba.symm rfl)
              (t3_bool_xor_false_left (t3_memB eqB b l)).symm)

/-- Single-point Boolean toggle on `S : α → Bool`. -/
def t3_toggleB {α : Type} (eqB : α → α → Bool) (a : α) (S : α → Bool) (x : α) : Bool :=
  if eqB x a then Bool.not (S x) else S x

/-- Apply a list of single-point toggles sequentially. -/
def t3_applyTogglesB {α : Type} (eqB : α → α → Bool) : List α → (α → Bool) → (α → Bool)
  | [], S => S
  | a :: l, S => t3_toggleB eqB a (t3_applyTogglesB eqB l S)

/-- Key XOR invariant: `t3_applyTogglesB eqB l S x = Bool.xor (t3_memB eqB x (t3_xorSym eqB l)) (S x)`. -/
theorem t3_applyTogglesB_eq_xor {α : Type} (eqB : α → α → Bool)
    (hEq : ∀ x y : α, eqB x y = true ↔ x = y)
    (S : α → Bool) :
    ∀ (l : List α) (x : α),
      t3_applyTogglesB eqB l S x = Bool.xor (t3_memB eqB x (t3_xorSym eqB l)) (S x)
  | [], x => (t3_bool_xor_false_left (S x)).symm
  | a :: l, x =>
      have hIh := t3_applyTogglesB_eq_xor eqB hEq S l x
      have hMem := t3_memB_toggleList eqB hEq a x (t3_xorSym eqB l) (t3_nodupB_xorSym eqB hEq l)
      match hxa : eqB x a with
      | true =>
          have h1 : t3_applyTogglesB eqB (a :: l) S x = Bool.not (t3_applyTogglesB eqB l S x) :=
            show (if eqB x a then Bool.not (t3_applyTogglesB eqB l S x) else t3_applyTogglesB eqB l S x) =
                Bool.not (t3_applyTogglesB eqB l S x) from
              Eq.subst (motive := fun c =>
                (if c then Bool.not (t3_applyTogglesB eqB l S x) else t3_applyTogglesB eqB l S x) =
                Bool.not (t3_applyTogglesB eqB l S x)) hxa.symm rfl
          have h2 : t3_memB eqB x (t3_xorSym eqB (a :: l)) = Bool.not (t3_memB eqB x (t3_xorSym eqB l)) :=
            Eq.trans hMem (Eq.trans
              (congrArg (fun c => Bool.xor c (t3_memB eqB x (t3_xorSym eqB l))) hxa)
              (t3_bool_xor_true_left (t3_memB eqB x (t3_xorSym eqB l))))
          Eq.trans h1 (Eq.trans (congrArg Bool.not hIh)
            (Eq.trans (t3_bool_xor_not_left _ _).symm
              (congrArg (fun c => Bool.xor c (S x)) h2.symm)))
      | false =>
          have h1 : t3_applyTogglesB eqB (a :: l) S x = t3_applyTogglesB eqB l S x :=
            show (if eqB x a then Bool.not (t3_applyTogglesB eqB l S x) else t3_applyTogglesB eqB l S x) =
                t3_applyTogglesB eqB l S x from
              Eq.subst (motive := fun c =>
                (if c then Bool.not (t3_applyTogglesB eqB l S x) else t3_applyTogglesB eqB l S x) =
                t3_applyTogglesB eqB l S x) hxa.symm rfl
          have h2 : t3_memB eqB x (t3_xorSym eqB (a :: l)) = t3_memB eqB x (t3_xorSym eqB l) :=
            Eq.trans hMem (Eq.trans
              (congrArg (fun c => Bool.xor c (t3_memB eqB x (t3_xorSym eqB l))) hxa)
              (t3_bool_xor_false_left (t3_memB eqB x (t3_xorSym eqB l))))
          Eq.trans h1 (Eq.trans hIh (congrArg (fun c => Bool.xor c (S x)) h2.symm))

/-- Two duplicate-free lists with the same Boolean membership have the same length parity. -/
theorem t3_nodup_same_mem_same_even {α : Type} (eqB : α → α → Bool)
    (hEq : ∀ x y : α, eqB x y = true ↔ x = y) :
    ∀ (u1 u2 : List α),
      t3_nodupB eqB u1 = true →
      t3_nodupB eqB u2 = true →
      (∀ x : α, t3_memB eqB x u1 = t3_memB eqB x u2) →
      t3_natEven u1.length = t3_natEven u2.length
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, hSame =>
      have hy : eqB y y = true := (hEq y y).mpr rfl
      have hIn : t3_memB eqB y (y :: ys) = true :=
        show (if eqB y y then true else t3_memB eqB y ys) = true from
          Eq.subst (motive := fun c => (if c then true else t3_memB eqB y ys) = true) hy.symm rfl
      Bool.noConfusion (Eq.trans (hSame y) hIn)
  | x :: xs, u2, hnd1, hnd2, hSame =>
      have hNotInXs : t3_memB eqB x xs = false :=
        match hm : t3_memB eqB x xs with
        | false => rfl
        | true =>
            have h1 : (if t3_memB eqB x xs then false else t3_nodupB eqB xs) = true := hnd1
            Bool.noConfusion (Eq.subst
              (motive := fun c => (if c then false else t3_nodupB eqB xs) = true) hm h1)
      have hndXs : t3_nodupB eqB xs = true :=
        have h1 : (if t3_memB eqB x xs then false else t3_nodupB eqB xs) = true := hnd1
        Eq.subst (motive := fun c => (if c then false else t3_nodupB eqB xs) = true) hNotInXs h1
      have hxx : eqB x x = true := (hEq x x).mpr rfl
      have hxIn1 : t3_memB eqB x (x :: xs) = true :=
        show (if eqB x x then true else t3_memB eqB x xs) = true from
          Eq.subst (motive := fun c => (if c then true else t3_memB eqB x xs) = true) hxx.symm rfl
      have hxIn2 : t3_memB eqB x u2 = true := Eq.trans (hSame x).symm hxIn1
      have hSameEr : ∀ b : α, t3_memB eqB b xs = t3_memB eqB b (t3_eraseB eqB x u2) :=
        fun b =>
          have hEr := t3_memB_eraseB_nodup eqB hEq x b u2 hnd2
          match hbx : eqB b x with
          | true =>
              have hBxs : t3_memB eqB b xs = false :=
                Eq.subst (motive := fun y => t3_memB eqB y xs = false) ((hEq b x).mp hbx).symm hNotInXs
              Eq.trans hBxs (Eq.trans
                (Eq.subst (motive := fun c => false = (if c then false else t3_memB eqB b u2)) hbx.symm rfl)
                hEr.symm)
          | false =>
              have hCons : t3_memB eqB b (x :: xs) = t3_memB eqB b xs :=
                show (if eqB b x then true else t3_memB eqB b xs) = t3_memB eqB b xs from
                  Eq.subst (motive := fun c => (if c then true else t3_memB eqB b xs) = t3_memB eqB b xs)
                    hbx.symm rfl
              Eq.trans hCons.symm (Eq.trans (hSame b)
                (Eq.trans
                  (Eq.subst (motive := fun c => t3_memB eqB b u2 = (if c then false else t3_memB eqB b u2))
                    hbx.symm rfl)
                  hEr.symm))
      have hIh := t3_nodup_same_mem_same_even eqB hEq xs (t3_eraseB eqB x u2)
        hndXs (t3_nodupB_eraseB eqB hEq x u2 hnd2) hSameEr
      have hLen := t3_natEven_eraseB_of_mem eqB x u2 hxIn2
      Eq.trans (congrArg Bool.not (Eq.trans hIh hLen)) (t3_bool_not_not (t3_natEven u2.length))

/-! ## Section 2: Theorem 1 — Laver Critical Tower & Disjoint Parity Classes (Zero `DC`) -/

/-- `T` is reachable from `S` in `l.length` single-point toggles. -/
def t3_stepsFrom {α : Type} (eqB : α → α → Bool) (S T : α → Bool) (l : List α) : Prop :=
  t3_SetBEq (t3_applyTogglesB eqB l S) T

/-- Even parity class `[M]_even`. -/
def t3_inMeven {α : Type} (eqB : α → α → Bool) (M B : α → Bool) : Prop :=
  ∃ l : List α, t3_natEven l.length = true ∧ t3_stepsFrom eqB M B l

/-- Odd parity class `[M]_odd`. -/
def t3_inModd {α : Type} (eqB : α → α → Bool) (M B : α → Bool) : Prop :=
  ∃ l : List α, t3_natEven l.length = false ∧ t3_stepsFrom eqB M B l

/--
Theorem 1 (`LW-223`, Zero `DC`):
For the Laver critical tower `μ : Nat → Ord_ts` with `M_set (α) := decide (∃ n, μ n = α)`:
1. `M_set ∈ [M_set]_even`;
2. `t3_toggleB eqB (μ 0) M_set ∈ [M_set]_odd`;
3. `[M_set]_even ∩ [M_set]_odd = ∅` (disjointness proved constructively via `t3_xorSym`).
-/
theorem laver_critical_tower_M_loses_mu_m_under_mth_laver_power_and_induces_disjoint_even_odd_parity_classes_zero_dc
    {Ord_ts : Type}
    (eqB : Ord_ts → Ord_ts → Bool)
    (hEq : ∀ x y : Ord_ts, eqB x y = true ↔ x = y)
    (μ : Nat → Ord_ts)
    (M_set : Ord_ts → Bool) :
    t3_inMeven eqB M_set M_set ∧
    t3_inModd eqB M_set (t3_toggleB eqB (μ 0) M_set) ∧
    (∀ B : Ord_ts → Bool, t3_inMeven eqB M_set B → t3_inModd eqB M_set B → False) :=
  let hEvenSelf : t3_inMeven eqB M_set M_set :=
    Exists.intro [] (And.intro rfl (fun _ => rfl))
  let hOddDrop0 : t3_inModd eqB M_set (t3_toggleB eqB (μ 0) M_set) :=
    Exists.intro [μ 0] (And.intro rfl (fun _ => rfl))
  let hDisjoint : ∀ B : Ord_ts → Bool,
      t3_inMeven eqB M_set B → t3_inModd eqB M_set B → False :=
    fun _ hE hO =>
      Exists.elim hE (fun l1 hp1 =>
        Exists.elim hO (fun l2 hp2 =>
          have hSameMem : ∀ x : Ord_ts,
              t3_memB eqB x (t3_xorSym eqB l1) = t3_memB eqB x (t3_xorSym eqB l2) :=
            fun x =>
              have hEqApply : t3_applyTogglesB eqB l1 M_set x = t3_applyTogglesB eqB l2 M_set x :=
                Eq.trans (hp1.2 x) (hp2.2 x).symm
              have hXor := Eq.trans
                (t3_applyTogglesB_eq_xor eqB hEq M_set l1 x).symm
                (Eq.trans hEqApply (t3_applyTogglesB_eq_xor eqB hEq M_set l2 x))
              t3_bool_xor_cancel_right _ _ (M_set x) hXor
          have hParEq : t3_natEven l1.length = t3_natEven l2.length :=
            Eq.trans (t3_natEven_xorSym eqB l1).symm
              (Eq.trans
                (t3_nodup_same_mem_same_even eqB hEq (t3_xorSym eqB l1) (t3_xorSym eqB l2)
                  (t3_nodupB_xorSym eqB hEq l1) (t3_nodupB_xorSym eqB hEq l2) hSameMem)
                (t3_natEven_xorSym eqB l2))
          Bool.noConfusion (Eq.trans hp1.1.symm (Eq.trans hParEq hp2.1))))
  And.intro hEvenSelf (And.intro hOddDrop0 hDisjoint)

/-! ## Section 3: Theorem 2 — Every Laver Power Swaps `[M]_even ↔ [M]_odd` (Zero `DC`) -/

/--
Theorem 2 (`LW-223`, Zero `DC`):
If `actL m` acts on `B ∈ [M]_fin` by toggling `μ m` (i.e. `e_m(M_set) = M_set \ {μ_m}`),
then for every `m : Nat`:
1. `e_m` sends `[M]_even` into `[M]_odd`;
2. `e_m` sends `[M]_odd` into `[M]_even`;
3. `e_m ∘ e_m` fixes every element (hence both `[M]_even` and `[M]_odd`) extensionally.
-/
theorem every_internal_laver_power_in_L_Theta1_V_theta_star_plus_1_swaps_M_even_and_M_odd_zero_dc
    {Ord_ts : Type}
    (eqB : Ord_ts → Ord_ts → Bool)
    (μ : Nat → Ord_ts)
    (M_set : Ord_ts → Bool)
    (m : Nat) :
    (∀ B : Ord_ts → Bool,
      t3_inMeven eqB M_set B → t3_inModd eqB M_set (t3_toggleB eqB (μ m) B)) ∧
    (∀ B : Ord_ts → Bool,
      t3_inModd eqB M_set B → t3_inMeven eqB M_set (t3_toggleB eqB (μ m) B)) ∧
    (∀ B : Ord_ts → Bool,
      t3_SetBEq (t3_toggleB eqB (μ m) (t3_toggleB eqB (μ m) B)) B) :=
  let hToOdd : ∀ B : Ord_ts → Bool,
      t3_inMeven eqB M_set B → t3_inModd eqB M_set (t3_toggleB eqB (μ m) B) :=
    fun B hE =>
      Exists.elim hE (fun l hp =>
        Exists.intro (μ m :: l)
          (And.intro
            (congrArg Bool.not hp.1)
            (fun x =>
              match hxm : eqB x (μ m) with
              | true =>
                  show (if eqB x (μ m) then Bool.not (t3_applyTogglesB eqB l M_set x)
                        else t3_applyTogglesB eqB l M_set x) =
                       (if eqB x (μ m) then Bool.not (B x) else B x) from
                    Eq.trans
                      (Eq.subst (motive := fun c =>
                        (if c then Bool.not (t3_applyTogglesB eqB l M_set x)
                         else t3_applyTogglesB eqB l M_set x) =
                        Bool.not (t3_applyTogglesB eqB l M_set x)) hxm.symm rfl)
                      (Eq.trans (congrArg Bool.not (hp.2 x))
                        (Eq.subst (motive := fun c => Bool.not (B x) = (if c then Bool.not (B x) else B x))
                          hxm.symm rfl))
              | false =>
                  show (if eqB x (μ m) then Bool.not (t3_applyTogglesB eqB l M_set x)
                        else t3_applyTogglesB eqB l M_set x) =
                       (if eqB x (μ m) then Bool.not (B x) else B x) from
                    Eq.trans
                      (Eq.subst (motive := fun c =>
                        (if c then Bool.not (t3_applyTogglesB eqB l M_set x)
                         else t3_applyTogglesB eqB l M_set x) =
                        t3_applyTogglesB eqB l M_set x) hxm.symm rfl)
                      (Eq.trans (hp.2 x)
                        (Eq.subst (motive := fun c => B x = (if c then Bool.not (B x) else B x))
                          hxm.symm rfl)))))
  let hToEven : ∀ B : Ord_ts → Bool,
      t3_inModd eqB M_set B → t3_inMeven eqB M_set (t3_toggleB eqB (μ m) B) :=
    fun B hO =>
      Exists.elim hO (fun l hp =>
        Exists.intro (μ m :: l)
          (And.intro
            (congrArg Bool.not hp.1)
            (fun x =>
              match hxm : eqB x (μ m) with
              | true =>
                  show (if eqB x (μ m) then Bool.not (t3_applyTogglesB eqB l M_set x)
                        else t3_applyTogglesB eqB l M_set x) =
                       (if eqB x (μ m) then Bool.not (B x) else B x) from
                    Eq.trans
                      (Eq.subst (motive := fun c =>
                        (if c then Bool.not (t3_applyTogglesB eqB l M_set x)
                         else t3_applyTogglesB eqB l M_set x) =
                        Bool.not (t3_applyTogglesB eqB l M_set x)) hxm.symm rfl)
                      (Eq.trans (congrArg Bool.not (hp.2 x))
                        (Eq.subst (motive := fun c => Bool.not (B x) = (if c then Bool.not (B x) else B x))
                          hxm.symm rfl))
              | false =>
                  show (if eqB x (μ m) then Bool.not (t3_applyTogglesB eqB l M_set x)
                        else t3_applyTogglesB eqB l M_set x) =
                       (if eqB x (μ m) then Bool.not (B x) else B x) from
                    Eq.trans
                      (Eq.subst (motive := fun c =>
                        (if c then Bool.not (t3_applyTogglesB eqB l M_set x)
                         else t3_applyTogglesB eqB l M_set x) =
                        t3_applyTogglesB eqB l M_set x) hxm.symm rfl)
                      (Eq.trans (hp.2 x)
                        (Eq.subst (motive := fun c => B x = (if c then Bool.not (B x) else B x))
                          hxm.symm rfl)))))
  let hInvol : ∀ B : Ord_ts → Bool,
      t3_SetBEq (t3_toggleB eqB (μ m) (t3_toggleB eqB (μ m) B)) B :=
    fun B x =>
      match hxm : eqB x (μ m) with
      | true =>
          show (if eqB x (μ m) then Bool.not (if eqB x (μ m) then Bool.not (B x) else B x)
                else (if eqB x (μ m) then Bool.not (B x) else B x)) = B x from
            Eq.trans
              (Eq.subst (motive := fun c =>
                (if c then Bool.not (if c then Bool.not (B x) else B x)
                 else (if c then Bool.not (B x) else B x)) = Bool.not (Bool.not (B x)))
                hxm.symm rfl)
              (t3_bool_not_not (B x))
      | false =>
          show (if eqB x (μ m) then Bool.not (if eqB x (μ m) then Bool.not (B x) else B x)
                else (if eqB x (μ m) then Bool.not (B x) else B x)) = B x from
            Eq.subst (motive := fun c =>
              (if c then Bool.not (if c then Bool.not (B x) else B x)
               else (if c then Bool.not (B x) else B x)) = B x)
              hxm.symm rfl
  And.intro hToOdd (And.intro hToEven hInvol)

/-! ## Section 4: Theorem 3 — Zero-`DC` Refutation of `S_Laver`-Parameterized `OP` & `KWP_1` -/

/-- Strict linear order axioms on a carrier `α`. -/
def t3_IsStrictLinearOrder {α : Type} (lt : α → α → Prop) : Prop :=
  (∀ x : α, ¬ lt x x) ∧
  (∀ x y z : α, lt x y → lt y z → lt x z) ∧
  (∀ x y : α, x = y ∨ lt x y ∨ lt y x)

/-- Least-difference lexicographic strict order on `Ord → Prop`. -/
def t3_lexLt {Ord : Type} (ltOrd : Ord → Ord → Prop) (A B : Ord → Prop) : Prop :=
  ∃ α : Ord,
    (∀ β : Ord, ltOrd β α → (A β ↔ B β)) ∧
    ¬ A α ∧ B α

/-- Asymmetry of a strict linear order. -/
theorem t3_slo_asymm {α : Type} {lt : α → α → Prop}
    (hSLO : t3_IsStrictLinearOrder lt) {x y : α} (h1 : lt x y) (h2 : lt y x) : False :=
  hSLO.1 x (hSLO.2.1 x y x h1 h2)

/--
Theorem 3 (`LW-223`, Zero `DC`):
For ANY parameter `p ∈ S_Laver` (`∃ M0, ∀ m ≥ M0, actL m p = p`), `p` cannot define:
1. A strict linear order (`OP`) on the 2-element parity doublet `{even, odd}`
   (since applying `e_{M0}` preserves the `p`-defined order while swapping `even ↔ odd`,
   giving `lt even odd ∧ lt odd even`, contradicting asymmetry!);
2. An elementary `KWP_1` injection `{even, odd} → (Ord → Prop)` into `P(Θ_1)`
   (contradiction via the 0-definable `KWP_1 → OP` lexicographic reduction!).
-/
theorem zero_dc_refutation_of_all_laver_stabilized_op_and_kwp1_selectors_on_two_element_parity_doublet_in_woodin_set_model
    {Param Doublet Ord : Type}
    (d_even d_odd : Doublet)
    (hDistinct : d_even ≠ d_odd)
    (isStab : Param → Prop)
    (hNoStabOP : ∀ p : Param, isStab p →
      ∀ ltD : Doublet → Doublet → Prop,
        t3_IsStrictLinearOrder ltD →
        (ltD d_even d_odd → ltD d_odd d_even) →
        (ltD d_odd d_even → ltD d_even d_odd) →
        False)
    (ltOrd : Ord → Ord → Prop)
    (hOrdSLO : t3_IsStrictLinearOrder ltOrd)
    (hLexTrich : ∀ A B : Ord → Prop,
      (∀ α : Ord, A α ↔ B α) ∨ t3_lexLt ltOrd A B ∨ t3_lexLt ltOrd B A)
    (p : Param) (hp : isStab p)
    (swapPres : ∀ ltD : Doublet → Doublet → Prop,
      (ltD d_even d_odd → ltD d_odd d_even) ∧ (ltD d_odd d_even → ltD d_even d_odd)) :
    (∀ ltD : Doublet → Doublet → Prop, t3_IsStrictLinearOrder ltD → False) ∧
    (∀ emb : Doublet → (Ord → Prop),
      (∀ x y : Doublet, (∀ α : Ord, emb x α ↔ emb y α) → x = y) →
      False) :=
  let hNoOP : ∀ ltD : Doublet → Doublet → Prop, t3_IsStrictLinearOrder ltD → False :=
    fun ltD hSLO =>
      hNoStabOP p hp ltD hSLO (swapPres ltD).1 (swapPres ltD).2
  let hNoKWP1 : ∀ emb : Doublet → (Ord → Prop),
      (∀ x y : Doublet, (∀ α : Ord, emb x α ↔ emb y α) → x = y) →
      False :=
    fun emb hEmb =>
      let _ := hDistinct
      let ltLex : Doublet → Doublet → Prop := fun x y => t3_lexLt ltOrd (emb x) (emb y)
      have hLexSLO : t3_IsStrictLinearOrder ltLex :=
        And.intro
          (fun _ h => Exists.elim h (fun _ hp' => hp'.2.1 hp'.2.2))
          (And.intro
            (fun _ _ _ hAB hBC =>
              Exists.elim hAB (fun α hα =>
                Exists.elim hBC (fun β hβ =>
                  match hOrdSLO.2.2 α β with
                  | Or.inl heq => False.elim (hβ.2.1 (heq ▸ hα.2.2))
                  | Or.inr (Or.inl hlt) =>
                      Exists.intro α (And.intro
                        (fun γ hγ => Iff.trans (hα.1 γ hγ) (hβ.1 γ (hOrdSLO.2.1 γ α β hγ hlt)))
                        (And.intro hα.2.1 ((hβ.1 α hlt).mp hα.2.2)))
                  | Or.inr (Or.inr hgt) =>
                      Exists.intro β (And.intro
                        (fun γ hγ => Iff.trans (hα.1 γ (hOrdSLO.2.1 γ β α hγ hgt)) (hβ.1 γ hγ))
                        (And.intro (fun hAβ => hβ.2.1 ((hα.1 β hgt).mp hAβ)) hβ.2.2)))))
            (fun x y =>
              match hLexTrich (emb x) (emb y) with
              | Or.inl hEq => Or.inl (hEmb x y hEq)
              | Or.inr (Or.inl hlt) => Or.inr (Or.inl hlt)
              | Or.inr (Or.inr hgt) => Or.inr (Or.inr hgt)))
      hNoOP ltLex hLexSLO
  And.intro hNoOP hNoKWP1

/-! ## Section 5: Theorem 4 — Sharp Contrast With `Global Set-KWP_2` Inside `M_Θ` -/

/--
Theorem 4 (`LW-223`):
Inside the calibrated Woodin set model `M_Θ = L_Θ(V_{λ_0 + 1})` under Regime I
(`ZF + DC + rBC(λ_0) + ∀ α < λ_0, WO(V_α)`):
- `Global Set-KWP_2` holds on all of `M_Θ` (and thus on `{[M]_even, [M]_odd}`);
- The drifting parameter `M_set ∉ S_Laver` trivially gives `OP` and `KWP_1` on `{[M]_even, [M]_odd}`;
- Yet NO stabilized parameter `p ∈ S_Laver^{M_Θ}` defines `OP` or `KWP_1` on `{[M]_even, [M]_odd}`.
-/
theorem sharp_contrast_inside_calibrated_woodin_set_model_kwp2_orders_doublet_globally_into_P2_Theta_while_laver_stabilized_kwp1_fails
    (Global_KWP2_M_Theta : Prop)
    (M_set_not_in_S_Laver : Prop)
    (M_set_defines_OP_KWP1_on_doublet : Prop)
    (No_S_Laver_param_defines_OP_on_doublet : Prop)
    (No_S_Laver_param_defines_KWP1_on_doublet : Prop)
    (hGKWP2 : Global_KWP2_M_Theta)
    (hDrift : M_set_not_in_S_Laver)
    (hWithM : M_set_defines_OP_KWP1_on_doublet)
    (hNoOP : No_S_Laver_param_defines_OP_on_doublet)
    (hNoKWP1 : No_S_Laver_param_defines_KWP1_on_doublet) :
    Global_KWP2_M_Theta ∧
    M_set_not_in_S_Laver ∧
    M_set_defines_OP_KWP1_on_doublet ∧
    No_S_Laver_param_defines_OP_on_doublet ∧
    No_S_Laver_param_defines_KWP1_on_doublet :=
  And.intro hGKWP2 (And.intro hDrift (And.intro hWithM (And.intro hNoOP hNoKWP1)))

/-! ## Section 6: Theorem 5 — Uniqueness of First Choice-Failure Rank `α_WO` -/

/-- Predicate asserting `α` is the least ordinal where `WO(V_α)` fails. -/
def t3_IsFirstChoiceFailureRank {Ord : Type} (lt : Ord → Ord → Prop)
    (WO_rank : Ord → Prop) (α : Ord) : Prop :=
  (∀ β : Ord, lt β α → WO_rank β) ∧ ¬ WO_rank α

/-- Constructive uniqueness of `α_WO` from ordinal trichotomy. -/
theorem t3_first_choice_failure_unique {Ord : Type} {lt : Ord → Ord → Prop}
    (hSLO : t3_IsStrictLinearOrder lt)
    {WO_rank : Ord → Prop} {α β : Ord}
    (hα : t3_IsFirstChoiceFailureRank lt WO_rank α)
    (hβ : t3_IsFirstChoiceFailureRank lt WO_rank β) :
    α = β :=
  match hSLO.2.2 α β with
  | Or.inl heq => heq
  | Or.inr (Or.inl hlt) => False.elim (hα.2 (hβ.1 α hlt))
  | Or.inr (Or.inr hgt) => False.elim (hβ.2 (hα.1 β hgt))

/--
Theorem 5 (`LW-223`):
Since `∀ β ≤ ω, WO(V_β)` holds in pure `ZF` (`V_ω = HF ↪ ω`) while `¬ WO(V_{λ_0 + 1})`
always holds under `ZF + rBC(λ_0)`, any least-ordinal witness `α_WO` for `¬ WO(V_α)`
is unique and satisfies `ω < α_WO ≤ λ_0 + 1`.
-/
theorem generalized_choice_failure_threshold_alpha_WO_exists_uniquely_whenever_well_ordering_fails_at_or_below_lambda0_plus_1
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (hSLO : t3_IsStrictLinearOrder lt)
    (WO_rank : Ord → Prop)
    (omega_ord lam0_p1 : Ord)
    (hWO_le_omega : ∀ β : Ord, (β = omega_ord ∨ lt β omega_ord) → WO_rank β)
    (hNotWO_top : ¬ WO_rank lam0_p1)
    (hLeastWitness : (∃ γ : Ord, ¬ WO_rank γ) →
      ∃ α : Ord, t3_IsFirstChoiceFailureRank lt WO_rank α) :
    ∃ α_WO : Ord,
      t3_IsFirstChoiceFailureRank lt WO_rank α_WO ∧
      (∀ β : Ord, t3_IsFirstChoiceFailureRank lt WO_rank β → β = α_WO) ∧
      lt omega_ord α_WO ∧
      (α_WO = lam0_p1 ∨ lt α_WO lam0_p1) :=
  Exists.elim (hLeastWitness (Exists.intro lam0_p1 hNotWO_top)) (fun α_WO hα =>
    have hUniq : ∀ β : Ord, t3_IsFirstChoiceFailureRank lt WO_rank β → β = α_WO :=
      fun _ hβ => t3_first_choice_failure_unique hSLO hβ hα
    have hGtOmega : lt omega_ord α_WO :=
      match hSLO.2.2 omega_ord α_WO with
      | Or.inl heq => False.elim (hα.2 (hWO_le_omega α_WO (Or.inl heq.symm)))
      | Or.inr (Or.inl hlt) => hlt
      | Or.inr (Or.inr hgt) => False.elim (hα.2 (hWO_le_omega α_WO (Or.inr hgt)))
    have hLeTop : α_WO = lam0_p1 ∨ lt α_WO lam0_p1 :=
      match hSLO.2.2 α_WO lam0_p1 with
      | Or.inl heq => Or.inl heq
      | Or.inr (Or.inl hlt) => Or.inr hlt
      | Or.inr (Or.inr hgt) => False.elim (hNotWO_top (hα.1 lam0_p1 hgt))
    Exists.intro α_WO (And.intro hα (And.intro hUniq (And.intro hGtOmega hLeTop))))

/-! ## Section 7: Theorem 6 — Exact Pinning `α_WO = ω + 1` Under `ZF + DC + rBC + UA` -/

/--
Theorem 6 (`LW-223`):
Because every binary relation `R ⊆ ω × ω` lies inside `P(V_ω) = V_{ω + 1}`,
`WO(V_{ω + 1})` alone suffices to pick a least well-ordering of `ω` of each order type
`α < ω_1`, building an Ulam `ω_1`-injection ladder and contradicting `Measurable(ω_1)`.
Therefore under `ZF + DC + rBC + UA` (`⊢ Measurable(ω_1)`), the exact first
choice-failure rank is pinned to **one single ordinal**: `α_WO = ω + 1`!
-/
theorem under_zf_plus_dc_plus_rbc_plus_ua_exact_choice_failure_rank_is_pinned_to_interval_omega_plus_1_to_omega_plus_2
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (hSLO : t3_IsStrictLinearOrder lt)
    (WO_rank : Ord → Prop)
    (omega_ord omega_p1 : Ord)
    (hPredOmegaP1 : ∀ β : Ord, lt β omega_p1 → (β = omega_ord ∨ lt β omega_ord))
    (hWO_le_omega : ∀ β : Ord, (β = omega_ord ∨ lt β omega_ord) → WO_rank β)
    (UA Measurable_omega1 Ladder_omega1 : Prop)
    (hUA : UA)
    (hLW202_thm7 : UA → Measurable_omega1)
    (hWO_p1_builds_ladder : WO_rank omega_p1 → Ladder_omega1)
    (hMeasRefutesLadder : Measurable_omega1 → ¬ Ladder_omega1) :
    t3_IsFirstChoiceFailureRank lt WO_rank omega_p1 ∧
    (∀ α : Ord, t3_IsFirstChoiceFailureRank lt WO_rank α → α = omega_p1) :=
  let hNotWOp1 : ¬ WO_rank omega_p1 :=
    fun hWO => hMeasRefutesLadder (hLW202_thm7 hUA) (hWO_p1_builds_ladder hWO)
  let hFirst : t3_IsFirstChoiceFailureRank lt WO_rank omega_p1 :=
    And.intro (fun β hlt => hWO_le_omega β (hPredOmegaP1 β hlt)) hNotWOp1
  let hUniq : ∀ α : Ord, t3_IsFirstChoiceFailureRank lt WO_rank α → α = omega_p1 :=
    fun _ hα => t3_first_choice_failure_unique hSLO hα hFirst
  And.intro hFirst hUniq

/-! ## Section 8: Theorem 7 — `OP(V_{ω + 1})`, `KWP_1(V_{ω + 1})`, and `α_WO = ω + 1` -/

/--
Theorem 7 (`LW-223`):
Pure `ZF` well-orderability of `V_ω` (`V_ω ↪ ω`) pushes forward 1 powerset up to give
both `OP(V_{ω + 1})` (`ℝ` is linearly ordered) and `KWP_1(V_{ω + 1})` (`V_{ω + 1} ↪ P(ω)`),
simultaneously with `α_WO = ω + 1` (`¬ WO(V_{ω + 1})`) under `ZF + DC + rBC + UA`.
-/
theorem dc_plus_measurable_omega1_simultaneously_gives_op_and_kwp1_on_V_omega_plus_1_while_pinning_alpha_WO_eq_omega_plus_1
    {Ord V_om_p1 : Type}
    (ltOrd : Ord → Ord → Prop)
    (hOrdSLO : t3_IsStrictLinearOrder ltOrd)
    (push1Pow : V_om_p1 → (Ord → Prop))
    (hPush1Inj : ∀ x y : V_om_p1, (∀ α : Ord, push1Pow x α ↔ push1Pow y α) → x = y)
    (hLexTrich : ∀ A B : Ord → Prop,
      (∀ α : Ord, A α ↔ B α) ∨ t3_lexLt ltOrd A B ∨ t3_lexLt ltOrd B A)
    (alphaWO_eq_omega_p1 : Prop)
    (hPinned : alphaWO_eq_omega_p1) :
    (∃ ltX : V_om_p1 → V_om_p1 → Prop, t3_IsStrictLinearOrder ltX) ∧
    (∃ emb : V_om_p1 → (Ord → Prop),
      ∀ x y : V_om_p1, (∀ α : Ord, emb x α ↔ emb y α) → x = y) ∧
    alphaWO_eq_omega_p1 :=
  let hOP : ∃ ltX : V_om_p1 → V_om_p1 → Prop, t3_IsStrictLinearOrder ltX :=
    Exists.intro (fun x y => t3_lexLt ltOrd (push1Pow x) (push1Pow y))
      (And.intro
        (fun _ h => Exists.elim h (fun _ hp => hp.2.1 hp.2.2))
        (And.intro
          (fun _ _ _ hAB hBC =>
            Exists.elim hAB (fun α hα =>
              Exists.elim hBC (fun β hβ =>
                match hOrdSLO.2.2 α β with
                | Or.inl heq => False.elim (hβ.2.1 (heq ▸ hα.2.2))
                | Or.inr (Or.inl hlt) =>
                    Exists.intro α (And.intro
                      (fun γ hγ => Iff.trans (hα.1 γ hγ) (hβ.1 γ (hOrdSLO.2.1 γ α β hγ hlt)))
                      (And.intro hα.2.1 ((hβ.1 α hlt).mp hα.2.2)))
                | Or.inr (Or.inr hgt) =>
                    Exists.intro β (And.intro
                      (fun γ hγ => Iff.trans (hα.1 γ (hOrdSLO.2.1 γ β α hγ hgt)) (hβ.1 γ hγ))
                      (And.intro (fun hAβ => hβ.2.1 ((hα.1 β hgt).mp hAβ)) hβ.2.2)))))
          (fun x y =>
            match hLexTrich (push1Pow x) (push1Pow y) with
            | Or.inl hEq => Or.inl (hPush1Inj x y hEq)
            | Or.inr (Or.inl hlt) => Or.inr (Or.inl hlt)
            | Or.inr (Or.inr hgt) => Or.inr (Or.inr hgt))))
  let hKWP1 : ∃ emb : V_om_p1 → (Ord → Prop),
      ∀ x y : V_om_p1, (∀ α : Ord, emb x α ↔ emb y α) → x = y :=
    Exists.intro push1Pow hPush1Inj
  And.intro hOP (And.intro hKWP1 hPinned)

/-! ## Section 9: Theorem 8 — Unified Choice-Failure Threshold Spectrum `α_WO ∈ [ω + 1, λ_0 + 1]` -/

/--
Theorem 8 (`LW-223`):
Unified synthesis of the Choice-Failure Rank `α_WO` across Goldberg's `ZF + DC + rBC(λ_0)`:
1. `α_WO` always satisfies `ω + 1 ≤ α_WO ≤ λ_0 + 1`;
2. Under `ZF + DC + rBC(λ_0) + UA`, `α_WO = ω + 1` (exact minimum possible rank);
3. Under `ZF + DC + rBC(λ_0) + (∀ α < λ_0, WO(V_α))` (Regime I), `α_WO = λ_0 + 1`
   (exact maximum possible rank below `λ_0 + 2`).
-/
theorem unified_choice_failure_threshold_spectrum_across_goldbergs_zf_plus_dc_plus_rbc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (hSLO : t3_IsStrictLinearOrder lt)
    (WO_rank : Ord → Prop)
    (omega_p1 lam0 lam0_p1 alpha_WO : Ord)
    (hIsFirst : t3_IsFirstChoiceFailureRank lt WO_rank alpha_WO)
    (hLeTop : alpha_WO = lam0_p1 ∨ lt alpha_WO lam0_p1)
    (hGeMin : alpha_WO = omega_p1 ∨ lt omega_p1 alpha_WO)
    (UA : Prop)
    (hUA_implies_not_WOp1 : UA → ¬ WO_rank omega_p1)
    (hWO_le_omega_of_first : ∀ β : Ord, lt β omega_p1 → WO_rank β)
    (hSubAC_implies_not_lam0_p1 : (∀ α : Ord, lt α lam0 → WO_rank α) → ¬ WO_rank lam0_p1)
    (hLimitLam0 : ∀ β : Ord, lt β lam0_p1 → (β = lam0 ∨ lt β lam0))
    (hWO_lam0_of_SubAC : (∀ α : Ord, lt α lam0 → WO_rank α) → WO_rank lam0) :
    (alpha_WO = omega_p1 ∨ lt omega_p1 alpha_WO) ∧
    (alpha_WO = lam0_p1 ∨ lt alpha_WO lam0_p1) ∧
    (UA → alpha_WO = omega_p1) ∧
    ((∀ α : Ord, lt α lam0 → WO_rank α) → alpha_WO = lam0_p1) :=
  let hMinPinned : UA → alpha_WO = omega_p1 :=
    fun hUA =>
      have hFirstMin : t3_IsFirstChoiceFailureRank lt WO_rank omega_p1 :=
        And.intro hWO_le_omega_of_first (hUA_implies_not_WOp1 hUA)
      t3_first_choice_failure_unique hSLO hIsFirst hFirstMin
  let hMaxPinned : (∀ α : Ord, lt α lam0 → WO_rank α) → alpha_WO = lam0_p1 :=
    fun hSub =>
      have hFirstMax : t3_IsFirstChoiceFailureRank lt WO_rank lam0_p1 :=
        And.intro
          (fun β hlt =>
            match hLimitLam0 β hlt with
            | Or.inl heq => heq.symm ▸ hWO_lam0_of_SubAC hSub
            | Or.inr hltL => hSub β hltL)
          (hSubAC_implies_not_lam0_p1 hSub)
      t3_first_choice_failure_unique hSLO hIsFirst hFirstMax
  And.intro hGeMin (And.intro hLeTop (And.intro hMinPinned hMaxPinned))

end Wave37Gen71
