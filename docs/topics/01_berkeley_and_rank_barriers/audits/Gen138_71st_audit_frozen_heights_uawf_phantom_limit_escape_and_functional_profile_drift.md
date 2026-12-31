# 71st Adversarial Audit Report (`LW-423` · Wave 47 Gen-138 · Role B)

- **Campaign / Wave:** Campaign 4 Phase 3 Round 4 — Top-Ceiling C (`ZF + rBC(δ) (+ DC_ω)`) at `VerifyProtoBerkeley` Call #2 / `TwoMaps.lean`
- **Module:** `lean/standalone_cores/Wave47Gen138Cores.lean` (`300` lines, `namespace Wave47Gen138`, zero imports, all `t2_`-prefixed)
- **Verification:** `lean -DwarningAsError=true` → `COMPILE OK`; `Lean.collectAxioms` (`env.constants.map₁` & `map₂`) → `AUDIT map1=63 map2=0 total=63 bad=0`; `leanchecker Gen138RoleBCores` → `LEANCHECKER OK`

---

## Prosecuted False-Proof Trap

- **Deceptive Claim:** *"Once both ordinal landing heights `d(h) = D_*` and `e(h) = H_*` are frozen constant (zero ordinal ceiling drift) and `kRank` is injective (`UA_wf`) so every coordinate `s_N(n) = s^*(n)` stabilizes identically for `N > n`, `⟨(d_N, e_N)⟩` cannot drift anymore and `s^*` must be realized in `DoublyPinned`, yielding `False`."*
- **Verdict:** **FALSE (refuted constructively on well-founded `ω²`).** Freezing `(D_*, H_*)` does not compactify the space of infinite-domain embeddings `(d, e) : V_{h+1} → V_{H_*+1}`; internal functional disagreement moduli `M_N → ∞` can still drift inside the fixed interval `[D_*, H_*)`.

---

## Audit Target 1 — Doubly-Height-Frozen (`D_* = (1, 0), H_* = (2, 0)`), `UA_wf`-Injective Fork Model

- **Model Setup (`t2_Dom = Nat × Nat`, well-founded via `t2_lexLt_acc`):**
  - Frozen heights `t2_Dstar = (1, 0)`, `t2_Hstar = (2, 0)`.
  - Embedding family `t2_emb c (a, b) := (a, t2_shiftNat (c + 1) b)` fixes `D_*` (`t2_emb_fixes_Dstar`), fixes `H_*` (`t2_emb_fixes_Hstar`), and is strictly monotone (`t2_emb_strictMono`).
  - `t2_kRank = id` on `t2_Ultra = t2_Dom` is strictly injective (`t2_kRank_injective` — full `UA_wf`) and equivariant (`t2_kRank_equivariant`).
- **Verified Properties of `t2_DoublyPinnedFork`:**
  1. **Full `rBC`-Equivariance:** `t2_doublyPinned_equivariant`.
  2. **Strict Ceiling Bound Below Frozen `H_*`:** `t2_all_ranks_below_frozen_Hstar`.
  3. **Individual Finite Horizon:** `t2_doublyPinned_finite_horizon` (`K = M + c`).
  4. **Unique `OD` Phantom Limit `t2_sStar k = (1, 0)`:** Fixed by every `t2_emb c` (`t2_sStar_fixed_by_all_emb`); every layer `N` is inhabited by `t2_fSeq N` (`t2_fSeq_doublyPinned`), has unique ultrafilter prefixes under `UA_wf` (`t2_uawf_unique_prefix`), and stabilizes pointwise for all `N > k` (`t2_fSeq_stabilizes_to_sStar`).
  5. **Unrealizability:** `¬ t2_DoublyPinnedFork t2_sStar` (`t2_phantom_sStar_unrealizable`).

---

## Audit Target 2 — Sub-`H_*` Cofinal Rank-Accumulation Diagnostic

- **`t2_sub_Hstar_cofinal_accumulation`:** Every valid doubly-pinned fork produces an infinite strictly increasing tail of ranks `(1, b_k)` trapped strictly inside `[D_*, H_*) = [(1, 0), (2, 0))` — proving that infinite splitting below a frozen ceiling `H_*` forces accumulation of infinitely many distinct Ketonen ranks inside `(h, H_*)`.
- **Master Synthesis:** `t2_gen138_roleB_master_synthesis` bundles all eight core theorems with zero axioms.
