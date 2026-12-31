# Wave 37 Gen-99 — Track 1 (`LW-305`, `v1.94.0-gen99`)

**Milestone:** 175th Total Module & 145,000+ Total Lines Milestone  
**Core Formalization:** `/working_dir/c_6705a5668959e9be/Gen99Track1Cores.lean` (331 lines, 13,711 bytes)  
**Namespace:** `Wave37Gen99`  
**Mode:** Fast-Track Zero-Axiom (`[]`), Standalone Lean 4 (`v4.36.0`), Zero Imports, Zero `Classical` / `DC` / `AC` / `propext` / `funext`

## 1. Mathematical Target

Complete normal-form uniqueness and faithfulness of Richard Thompson's infinite positive monoid $F^+$ acting on the critical spine $K \cong \mathbb{N}$, together with infinite non-finite-generation:

- $\mathrm{evalOuter}(xs) \equiv \mathrm{evalOuter}(ys) \iff xs = ys$ for all ascending normal-form words $xs, ys$.
- $\forall M \in \mathbb{N},\; R_{M+1} \notin \langle R_0, \dots, R_M \rangle^+$.

The step generator is modeled purely constructively on `Nat` via `Nat.decLt`:

- `t1_step a n := if n < a then n else Nat.succ n`
- `t1_evalOuter [] n := n`
- `t1_evalOuter (a :: xs) n := t1_step a (t1_evalOuter xs n)`
- `t1_IsAscFrom : Nat → List Nat → Prop` (indexed inductive with `set_option genInjectivity false in`) and `t1_IsAsc xs := t1_IsAscFrom 0 xs`.
- `t1_AllLe (M : Nat) : List Nat → Prop` bounding all generator indices in a word by `M`.

## 2. Public `t1_`-Prefixed Theorems (8 Required Core Results)

1. `t1_evalOuter_fix_below`  
   `∀ {b : Nat} {xs : List Nat}, t1_IsAscFrom b xs → ∀ n : Nat, n < b → t1_evalOuter xs n = n`  
   Induction on `t1_IsAscFrom`: every generator index `a ≥ b > n` fixes `n`.

2. `t1_evalOuter_ge_self`  
   `∀ (xs : List Nat) (n : Nat), n ≤ t1_evalOuter xs n`  
   Structural induction on `xs` using `t1_step_ge_self`.

3. `t1_evalOuter_moves_head`  
   `(a : Nat) (xs' : List Nat) : a < t1_evalOuter (a :: xs') a`  
   Critical-point recovery: since `a ≤ t1_evalOuter xs' a`, applying `t1_step a` strictly increments the output above `a`.

4. `t1_asc_normal_form_unique`  
   `∀ (xs ys : List Nat) (b : Nat), t1_IsAscFrom b xs → t1_IsAscFrom b ys → (∀ n : Nat, t1_evalOuter xs n = t1_evalOuter ys n) → xs = ys`  
   Induction on `xs`: empty vs. non-empty is ruled out by `t1_evalOuter_moves_head`; for `a₁ :: xs'` vs. `b₁ :: ys'`, `Nat.lt_trichotomy` plus `t1_evalOuter_fix_below` and `t1_evalOuter_moves_head` forces `a₁ = b₁`, then peeling off `t1_step b₁` for `n ≥ b₁` (via `Nat.succ.inj`) and using fixation for `n < b₁` recovers pointwise equality of the tails.

5. `t1_thompson_comm`  
   `(b a n : Nat) (hba : b < a) : t1_step a (t1_step b n) = t1_step b (t1_step (Nat.pred a) n)`  
   Pure 3-region case split on `n < b`, `b ≤ n < pred a`, and `pred a ≤ n` using constructive `t1_lt_or_ge` and `t1_succ_pred_of_lt`.

6. `t1_normalizeOuter_sound`  
   `(w : List Nat) (n : Nat) : t1_evalOuter (t1_normalizeOuter w) n = t1_evalOuter w n`  
   Insertion-sort normalization (`t1_insertOuter` + `t1_normalizeOuter`) preserves pointwise evaluation using `t1_thompson_comm`.

7. `t1_normalizeOuter_asc_and_bound`  
   `(w : List Nat) (M : Nat) : t1_IsAsc (t1_normalizeOuter w) ∧ (t1_AllLe M w → t1_AllLe M (t1_normalizeOuter w))`  
   Normalizing any word produces a `0`-ascending normal form while never increasing the maximum generator index (since commutation only applies `Nat.pred`).

8. `t1_thompson_not_fin_gen`  
   `(M : Nat) (w : List Nat) (hBound : t1_AllLe M w) : ¬ (∀ n : Nat, t1_evalOuter w n = t1_step (Nat.succ M) n)`  
   Backward contradiction: if `w` with all indices `≤ M` evaluated identically to `R_{M+1}`, then `t1_normalizeOuter w` and `[M + 1]` would be two ascending normal forms with the same action on `Nat`. By `t1_asc_normal_form_unique`, `t1_normalizeOuter w = [M + 1]`, contradicting `t1_AllLe M (t1_normalizeOuter w)` via `Nat.lt_irrefl M`.

## 3. Pure Zero-Axiom Helper Layer

To avoid `propext`, `funext`, `Classical`, `omega`, and `Quot.sound` in Lean 4 (`v4.36.0`), the file provides self-contained helpers: `t1_le_of_lt`, `t1_lt_or_ge`, `t1_le_of_not_lt`, `t1_pred_ge_of_lt`, `t1_pred_le`, `t1_succ_pred_of_lt`, `t1_step_lt`, `t1_step_ge`, `t1_step_ge_self`, `t1_isAscFrom_mono`, `t1_insertOuter_sound`, `t1_insertOuter_asc`, and `t1_insertOuter_allLe`.

## 4. Verification Results

- **Compiler check:** `lean -DwarningAsError=true Gen99Track1Cores.lean` → exit `0`
- **Object build:** `lean -DwarningAsError=true -o Gen99Track1Cores.olean Gen99Track1Cores.lean` → exit `0`
- **External checker:** `leanchecker Gen99Track1Cores` (with `LEAN_PATH=".:$(lean --print-libdir)"`) → exit `0`
- **Axiom audit (`Lean.collectAxioms`):**
  - `AUDIT map1: checked=81, bad=0`
  - `AUDIT map2: checked=0, bad=0`
- **Forbidden-token grep:** zero code matches (only line 19 comment mentioning zero `Classical`, `propext`, `funext`, `omega`).

## 5. Scope & Abstraction Boundary

This module formalizes the exact combinatorial action of the positive Thompson monoid $F^+$ on the ordinal index spine $\mathbb{N}$ (representing the critical sequence $K = \{\kappa_n : n \in \mathbb{N}\}$ in the left-distributive Laver shelf $A_j$ under `R_n(j) ↦ t1_step n`). Connecting `t1_step` to transfinite elementary embeddings $j_{(n)} : V_\lambda \to V_\lambda$ inside `ZFR` is an external set-theoretic interpretation outside the scope of this standalone zero-import Lean 4 kernel proof.
