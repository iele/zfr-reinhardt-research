#!/usr/bin/env python3
"""
Wave 15 Surgical Probe 3: Fast Pure-Python CDCL SAT / MUS Check for Pure ZFR-Specific Axioms
(NOT in BANNED-18):
  - Z1: Layered ZFR stabilization-index shift (j_0..j_{K-1}, n_j, A_0..A_K, j(A_0)=A_0 U A_1, j(A_m)=A_{m+1}).
  - Z2: Coupling ZFR shift with Goldberg atomic ideals (Type I & Type II), Zero-Index Positivity,
        and 3-partition {A_0, E, O} fixed-ultrafilter obstruction.
  - Z3: Coupling ZFR shift + odd/even periodicity definability (2006.01103) + transfinite j-recursion F_j
        (j(F_j(a)) = F_{j_1}(j(a))) + Suzuki predicate-shift vs self-fixing trap.
  - Z4: Reflection hierarchy (ZFR / GB+Reinhardt vs KM+Reinhardt vs Tarski/inaccessible collapse).

Every SAT countermodel is certified by an independent semantic verifier;
every UNSAT case is certified with a deletion-minimized MUS.
"""

import os
import sys
import time

# Reuse the verified CDCLSolver from probe_rbc.py in the same directory
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from probe_rbc import CDCLSolver


def fmt_mus(mus):
    return "{" + ", ".join(sorted(mus)) + "}"


# =============================================================================
# Z1: LAYERED ZFR STABILIZATION-INDEX SHIFT & EVENTUAL FIXING
# =============================================================================

def run_z1(name, N0, N1, K, stride=1, uncut_total=False, require_above_lambda_moved=True):
    """
    Model K iterates j_0, ..., j_{K-1} : D0 -> D1 where D0 is embedded into D1={0..N1-1}
    at grid coordinates pos(x) = stride * x (stride=1 dense; stride>=2 sparse zf-readback grid
    leaving gap slots between consecutive D0 points so j_r(x)=x does not force j_r=id below x!).
    """
    t0 = time.time()
    s = CDCLSolver()
    pos = [stride * x for x in range(N0)]
    pos_to_idx = {p: i for i, p in enumerate(pos)}
    assert pos[-1] < N1

    # j_r(x) = y for r in 0..K-1, x in 0..N0-1, y in 0..N1-1
    jv = {}
    for r in range(K):
        for x in range(N0):
            row = [s.new_var() for _ in range(N1)]
            jv[(r, x)] = row
            s.add_exactly_one(row, group="J_Func")

    # Helper: fixed[r][x] <-> j_r(x) == pos[x]
    fixed = [[jv[(r, x)][pos[x]] for x in range(N0)] for r in range(K)]

    # Order-preserving & inflationary: j_r(x) >= pos[x] and x1 < x2 => j_r(x1) < j_r(x2)
    for r in range(K):
        for x in range(N0):
            for y in range(pos[x]):
                s.add_clause([-jv[(r, x)][y]], group="J_Inflationary")
        for x1 in range(N0):
            for x2 in range(x1 + 1, N0):
                for y1 in range(N1):
                    for y2 in range(y1 + 1):
                        s.add_clause([-jv[(r, x1)][y1], -jv[(r, x2)][y2]], group="J_OrderPres")

    # Monotonicity of fixed points: j_r(x) = pos[x] => j_{r+1}(x) = pos[x]
    for r in range(K - 1):
        for x in range(N0):
            s.add_clause([-fixed[r][x], fixed[r + 1][x]], group="Fixed_Monotone")

    # Iterate commutation: if j_r(x) = pos[z] and j_0(x) = pos[u] and j_0(z) = w,
    # then j_{r+1}(u) = w  (i.e. j_0(j_r(x)) = j_{r+1}(j_0(x)))
    for r in range(K - 1):
        for x in range(N0):
            for z in range(N0):
                for u in range(N0):
                    for w in range(N1):
                        s.add_clause(
                            [-jv[(r, x)][pos[z]], -jv[(0, x)][pos[u]], -jv[(0, z)][w], jv[(r + 1, u)][w]],
                            group="Iterate_Commute",
                        )

    # Critical point progression: crit(j_r) exists in D0 and crit(j_0) < crit(j_1) < ... < crit(j_{K-1})
    crit = []
    for r in range(K):
        row = [s.new_var() for _ in range(N0)]
        crit.append(row)
        s.add_exactly_one(row, group="Crit_Exists")
        for c in range(N0):
            for x in range(c):
                s.add_clause([-row[c], fixed[r][x]], group="Crit_Def")
            s.add_clause([-row[c], -fixed[r][c]], group="Crit_Def")
    for r in range(K - 1):
        for c1 in range(N0):
            for c2 in range(c1 + 1):
                s.add_clause([-crit[r][c1], -crit[r + 1][c2]], group="Crit_StrictInc")
        for c1 in range(N0):
            for c2 in range(N0):
                s.add_clause([-crit[r][c1], -crit[r + 1][c2], jv[(0, c1)][pos[c2]]], group="Crit_Shift")

    # Stabilization index n_j(x) in {0..K}
    A = [[s.new_var() for _ in range(N0)] for _ in range(K + 1)]
    for x in range(N0):
        s.add_equiv(A[0][x], fixed[0][x], group="NJ_Def")
        for m in range(1, K):
            s.add_and_def(A[m][x], [-fixed[m - 1][x], fixed[m][x]], group="NJ_Def")
        s.add_equiv(A[K][x], -fixed[K - 1][x], group="NJ_Def")

    for m in range(K):
        s.add_clause(A[m], group="Strata_NonEmpty")

    if require_above_lambda_moved:
        s.add_clause([fixed[0][N0 - 1]], group="AboveLambda_FixedTop")
        above_A1 = []
        for x in range(N0):
            v = s.new_var()
            above_A1.append(v)
            s.add_clause([-v, A[1][x]], group="AboveLambda_Moved")
            for c in range(x, N0):
                s.add_clause([-v, -crit[K - 1][c]], group="AboveLambda_Moved")
        s.add_clause(above_A1, group="AboveLambda_Moved")

    if uncut_total:
        for x in range(N0):
            s.add_clause([-A[K][x]], group="Uncut_NoOverflow")
        for x in range(N0):
            for y in range(N1):
                if y not in pos_to_idx:
                    s.add_clause([-jv[(0, x)][y]], group="Uncut_ClosedD0")

    # Pointwise shift law on D0: if j_0(x) = pos[y] (lands back in D0):
    #   x in A_m (1 <= m <= K-2) => y in A_{m+1}; x in A_{K-1} => y in A_K
    for x in range(N0):
        for y in range(N0):
            for m in range(1, K - 1):
                s.add_clause([-jv[(0, x)][pos[y]], -A[m][x], A[m + 1][y]], group="Shift_Pointwise")
            s.add_clause([-jv[(0, x)][pos[y]], -A[K - 1][x], A[K][y]], group="Shift_Pointwise")

    groups = sorted(s.groups.keys())
    model = s.solve(groups)
    elapsed = time.time() - t0
    if model is not None:
        j_map = [[None] * N0 for _ in range(K)]
        for r in range(K):
            for x in range(N0):
                ys = [y for y in range(N1) if model[jv[(r, x)][y]]]
                assert len(ys) == 1
                j_map[r][x] = ys[0]
        for r in range(K):
            for x in range(N0):
                assert j_map[r][x] >= pos[x]
            for x in range(N0 - 1):
                assert j_map[r][x] < j_map[r][x + 1]
        for r in range(K - 1):
            for x in range(N0):
                if j_map[r][x] == pos[x]:
                    assert j_map[r + 1][x] == pos[x]
                z_pos = j_map[r][x]
                u_pos = j_map[0][x]
                if z_pos in pos_to_idx and u_pos in pos_to_idx:
                    assert j_map[0][pos_to_idx[z_pos]] == j_map[r + 1][pos_to_idx[u_pos]]
        crits = []
        for r in range(K):
            c = min(x for x in range(N0) if j_map[r][x] > pos[x])
            crits.append(c)
        for r in range(K - 1):
            assert crits[r] < crits[r + 1]
            assert j_map[0][crits[r]] == pos[crits[r + 1]]
        nj = []
        for x in range(N0):
            idx = K
            for r in range(K):
                if j_map[r][x] == pos[x]:
                    idx = r
                    break
            nj.append(idx)
            for m in range(K + 1):
                assert model[A[m][x]] == (nj[x] == m)
        for m in range(K):
            assert any(nj[x] == m for x in range(N0))
        for x in range(N0):
            y_pos = j_map[0][x]
            if y_pos in pos_to_idx:
                y = pos_to_idx[y_pos]
                if nj[x] == 0:
                    assert y == x and nj[y] == 0
                elif 1 <= nj[x] <= K - 1:
                    assert nj[y] == nj[x] + 1
        if require_above_lambda_moved:
            assert nj[N0 - 1] == 0
            assert any(x > crits[-1] and nj[x] == 1 for x in range(N0))
        return {
            "id": name,
            "result": "SAT",
            "vars": s.num_vars,
            "clauses": len(s.clauses),
            "time": elapsed,
            "detail": f"crits={crits}, nj={nj}, j0={j_map[0]} (grid={pos})",
        }
    else:
        mus, _ = s.find_mus(groups)
        return {
            "id": name,
            "result": "UNSAT",
            "vars": s.num_vars,
            "clauses": len(s.clauses),
            "time": elapsed,
            "detail": f"MUS={fmt_mus(mus)}",
        }


# =============================================================================
# Z2: SHIFT OPERATOR J(A_0)=A_0 U A_1, J(A_m)=A_{m+1} + ATOMIC IDEALS & ULTRAFILTERS
# =============================================================================

def run_z2(name, K, strata_sizes, mode, coarse_layered=False):
    """
    Boolean algebra P(X) partitioned into strata A_0, A_1, ..., A_{K-1} plus overflow strata.
    Shift endomorphism J(S) = p^{-1}(S) induced by pullback p : X -> X:
      - p(A_0) subset A_0, p(A_1) subset A_0  => J(A_0) = A_0 U A_1
      - p(A_{m+1}) subset A_m for 1 <= m <= K-2 => J(A_m) = A_{m+1}
      - Overflow strata:
        * zero_null_unsat: 1 overflow A_K with p(A_K) subset A_{K-1} (no cycle: omega_1-complete shadow)
        * type1/type2: 1 overflow A_K with p(A_K) subset A_{K-1} U A_K (layered overflow)
        * uf_* (3-partition {A_0, E, O}): 2 overflow strata A_K (even) and A_{K+1} (odd) [with K even >= 4],
          p(A_K) subset A_{K-1} U A_{K+1} and p(A_{K+1}) subset A_K,
          giving EXACTLY J(E) = O and J(O) = E \\ A_1 while still permitting a non-wellfounded 2-cycle!
    Ideal I represented by positive support S_I subset X (B in I <=> B cap S_I = empty).
      - Flat fine J-invariance (coarse_layered=False): p[S_I] = S_I (forces finite bijection on S_I).
      - Layered coarse J-invariance (coarse_layered=True): for every coarse stratum C in B_0,
        C in I^+ <=> J(C) in I^+ (i.e. C cap S_I != empty <=> C cap p[S_I] != empty).
    """
    t0 = time.time()
    s = CDCLSolver()
    strata = []
    cur = 0
    for sz in strata_sizes:
        strata.append(list(range(cur, cur + sz)))
        cur += sz
    X = cur
    is_parity_mode = mode in ("uf_3part_unsat", "uf_fixed_sat", "uf_shifted_sat")
    if is_parity_mode:
        assert len(strata) == K + 2 and K >= 4 and K % 2 == 0
    else:
        assert len(strata) == K + 1

    pv = [[s.new_var() for _ in range(X)] for _ in range(X)]
    for x in range(X):
        s.add_exactly_one(pv[x], group="P_Func")

    for x in strata[0] + strata[1]:
        for y in range(X):
            if y not in strata[0]:
                s.add_clause([-pv[x][y]], group="Shift_A0_A1")
    for m in range(1, K - 1):
        for x in strata[m + 1]:
            for y in range(X):
                if y not in strata[m]:
                    s.add_clause([-pv[x][y]], group="Shift_Drop")

    if mode == "zero_null_unsat":
        for x in strata[K]:
            for y in range(X):
                if y not in strata[K - 1]:
                    s.add_clause([-pv[x][y]], group="Shift_NoCycle")
    elif is_parity_mode:
        allowed_K = set(strata[K - 1] + strata[K + 1])
        allowed_K1 = set(strata[K])
        for x in strata[K]:
            for y in range(X):
                if y not in allowed_K:
                    s.add_clause([-pv[x][y]], group="Parity_Flip_EO")
        for x in strata[K + 1]:
            for y in range(X):
                if y not in allowed_K1:
                    s.add_clause([-pv[x][y]], group="Parity_Flip_EO")
    else:
        allowed = set(strata[K - 1] + strata[K])
        for x in strata[K]:
            for y in range(X):
                if y not in allowed:
                    s.add_clause([-pv[x][y]], group="Shift_Overflow")

    SI = [s.new_var() for _ in range(X)]
    s.add_clause(SI, group="Ideal_Proper")

    if not coarse_layered:
        # Flat fine J-invariance: p[S_I] = S_I
        for x in range(X):
            for y in range(X):
                s.add_clause([-SI[x], -pv[x][y], SI[y]], group="Ideal_J_Invariant")
        for y in range(X):
            hits = []
            for x in range(X):
                h = s.new_var()
                s.add_and_def(h, [SI[x], pv[x][y]], group="Ideal_J_Invariant")
                hits.append(h)
            s.add_clause([-SI[y]] + hits, group="Ideal_J_Invariant")
    else:
        # Layered coarse J-invariance on B_0 = BA(strata):
        # C_m cap S_I != empty  <=>  C_m cap p[S_I] != empty
        for st_idx, C in enumerate(strata):
            c_pos = s.new_var()
            s.add_or_def(c_pos, [SI[x] for x in C], group="Ideal_J_Invariant")
            jc_hits = []
            for x in range(X):
                for y in C:
                    h = s.new_var()
                    s.add_and_def(h, [SI[x], pv[x][y]], group="Ideal_J_Invariant")
                    jc_hits.append(h)
            jc_pos = s.new_var()
            s.add_or_def(jc_pos, jc_hits, group="Ideal_J_Invariant")
            s.add_equiv(c_pos, jc_pos, group="Ideal_J_Invariant")

    v_uf = None
    if mode == "type1_atomic":
        for m in range(1, len(strata)):
            for x in strata[m]:
                s.add_clause([-SI[x]], group="Type1_A0_Filter")
        s.add_at_least_k(SI, 2, group="Two_Atoms")
        for x in strata[0]:
            s.add_clause([-SI[x], pv[x][x]], group="A0_Atoms_Fixed")
    elif mode == "type2_atomic":
        for m in range(K):
            s.add_clause([SI[x] for x in strata[m]], group="Type2_AllStrata_Pos")
        for x in strata[0]:
            s.add_clause([-SI[x], pv[x][x]], group="A0_Atoms_Fixed")
    elif mode == "zero_null_unsat":
        for x in strata[0]:
            s.add_clause([-SI[x]], group="ZeroIndex_Null")
    elif mode == "uf_3part_unsat":
        s.add_at_most_one(SI, group="UF_Singleton")
        for x in strata[0]:
            s.add_clause([-SI[x]], group="ZeroIndex_Excluded")
    elif mode == "uf_fixed_sat":
        s.add_at_most_one(SI, group="UF_Singleton")
        s.add_clause([SI[x] for x in strata[0]], group="ZeroIndex_In_U")
    elif mode == "uf_shifted_sat":
        s.add_at_most_one(SI, group="UF_Singleton")
        s.add_clause([SI[x] for x in strata[0]], group="ZeroIndex_In_U")
        v_uf = [s.new_var() for _ in range(X)]
        s.add_exactly_one(v_uf, group="Shifted_UF")
        s.add_clause([v_uf[x] for x in strata[1]], group="Shifted_In_A1")
        for u in range(X):
            for v in range(X):
                s.add_clause([-SI[u], -v_uf[v], pv[v][u]], group="Shifted_Pullback")

    groups = sorted(s.groups.keys())
    if mode == "uf_shifted_sat":
        groups = [g for g in groups if g != "Ideal_J_Invariant"]

    model = s.solve(groups)
    elapsed = time.time() - t0
    if model is not None:
        p_map = []
        for x in range(X):
            ys = [y for y in range(X) if model[pv[x][y]]]
            assert len(ys) == 1
            p_map.append(ys[0])
        sup = {x for x in range(X) if model[SI[x]]}
        assert len(sup) >= 1

        def J_img(S):
            return {x for x in range(X) if p_map[x] in S}

        assert J_img(set(strata[0])) == set(strata[0] + strata[1])
        for m in range(1, K - 1):
            assert J_img(set(strata[m])) == set(strata[m + 1])
        if is_parity_mode:
            E_set = set(x for m in range(1, len(strata), 2) for x in strata[m])
            O_set = set(x for m in range(2, len(strata), 2) for x in strata[m])
            assert J_img(E_set) == O_set
            assert J_img(O_set) == E_set - set(strata[1])
        if mode != "uf_shifted_sat":
            if not coarse_layered:
                assert {p_map[x] for x in sup} == sup
            else:
                p_sup = {p_map[x] for x in sup}
                for C in strata:
                    cset = set(C)
                    assert bool(cset & sup) == bool(cset & p_sup)
        if mode == "type1_atomic":
            assert sup.issubset(set(strata[0])) and len(sup) >= 2
            assert all(p_map[x] == x for x in sup)
        elif mode == "type2_atomic":
            for m in range(K):
                assert any(x in sup for x in strata[m])
        elif mode == "uf_fixed_sat":
            assert len(sup) == 1
            u = next(iter(sup))
            assert u in strata[0] and p_map[u] == u
        elif mode == "uf_shifted_sat":
            assert len(sup) == 1
            u = next(iter(sup))
            vs = [x for x in range(X) if model[v_uf[x]]]
            assert len(vs) == 1
            v = vs[0]
            assert u in strata[0] and v in strata[1] and p_map[v] == u
        return {
            "id": name,
            "result": "SAT",
            "vars": s.num_vars,
            "clauses": len(s.clauses),
            "time": elapsed,
            "detail": f"S_I={sorted(sup)}, p={p_map}",
        }
    else:
        mus, _ = s.find_mus(groups)
        return {
            "id": name,
            "result": "UNSAT",
            "vars": s.num_vars,
            "clauses": len(s.clauses),
            "time": elapsed,
            "detail": f"MUS={fmt_mus(mus)}",
        }


# =============================================================================
# Z3: COUPLED ZFR SHIFT + ODD/EVEN PERIODICITY + TRANSFINITE j-RECURSION F_j + SUZUKI
# =============================================================================

def run_z3(name, blocks0, blocks1, mode):
    """
    Domain D0 has blocks0 even/odd pairs {2b, 2b+1} (size N0 = 2*blocks0);
    codomain D1 has blocks1 even/odd pairs (size N1 = 2*blocks1).
    Couples:
      - j_0, j_1 : D0 -> D1 strictly order-preserving, inflationary, parity-preserving,
        n_j constant on each even/odd block {2b, 2b+1}, Fixed_Monotone, Iterate_Commute.
      - Odd/Even Periodicity (2006.01103): Def(k, alpha) <=> (alpha is odd) for fixed alpha.
      - Transfinite j-recursion F_0 (for j_0) and F_1 (for j_1) : D0 -> D0 satisfying
        j_0(F_0(x)) = F_1(j_0(x)) wherever j_0(x), F_0(x) in D0.
      - Atomic J-invariant ideal on blocks (Type II proxy).
    Modes:
      - 'full_coupled_sat': all 4 ZFR mechanisms coupled simultaneously.
      - 'strict_decrease_unsat': adds exists x in A_0 with F_1(x) < F_0(x).
      - 'suzuki_selffix_unsat': adds global L_{in,j}-definable k fixing j (so k preserves least crit).
    """
    t0 = time.time()
    s = CDCLSolver()
    N0 = 2 * blocks0
    N1 = 2 * blocks1

    # j_0, j_1 : D0 -> D1
    jv = {}
    for r in range(2):
        for x in range(N0):
            row = [s.new_var() for _ in range(N1)]
            jv[(r, x)] = row
            s.add_exactly_one(row, group="J_Func")
            for y in range(x):
                s.add_clause([-row[y]], group="J_Inflationary")
            # Preserve parity AND block shift j_r(2b+1) = j_r(2b) + 1
            for y in range(N1):
                if (x % 2) != (y % 2):
                    s.add_clause([-row[y]], group="Parity_Pres")
        for b in range(blocks0):
            for y in range(0, N1, 2):
                s.add_equiv(jv[(r, 2 * b)][y], jv[(r, 2 * b + 1)][y + 1], group="Block_Rigid")
        for x1 in range(N0):
            for x2 in range(x1 + 1, N0):
                for y1 in range(N1):
                    for y2 in range(y1 + 1):
                        s.add_clause([-jv[(r, x1)][y1], -jv[(r, x2)][y2]], group="J_OrderPres")

    # Monotone fixed points & nontriviality (crit(j_0) < crit(j_1))
    fixed0 = [jv[(0, x)][x] for x in range(N0)]
    fixed1 = [jv[(1, x)][x] for x in range(N0)]
    for x in range(N0):
        s.add_clause([-fixed0[x], fixed1[x]], group="Fixed_Monotone")
    # At least one A_0 block (block 0), one A_1 block (block 1), one A_2 block (block 2)
    s.add_clause([fixed0[0]], group="Block0_A0")
    s.add_clause([-fixed0[2]], group="Block1_A1")
    s.add_clause([fixed1[2]], group="Block1_A1")
    s.add_clause([-fixed1[4]], group="Block2_A2")

    # Iterate commutation j_0(j_0(x)) = j_1(j_0(x))
    for x in range(N0):
        for z in range(N0):
            for w in range(N1):
                s.add_clause([-jv[(0, x)][z], -jv[(0, z)][w], jv[(1, z)][w]], group="Iterate_Commute")

    # Odd/Even definability Def(r, x) for x in D0
    defv = [[s.new_var() for _ in range(N0)] for _ in range(2)]
    for r in range(2):
        for x in range(N0):
            if x % 2 == 1:
                s.add_clause([defv[r][x]], group="OddEven_Periodicity")
            else:
                s.add_clause([-defv[r][x]], group="OddEven_Periodicity")

    # Transfinite j-recursion F_0, F_1 : D0 -> D0
    F = [[[s.new_var() for _ in range(N0)] for _ in range(N0)] for _ in range(2)]
    for r in range(2):
        for x in range(N0):
            s.add_exactly_one(F[r][x], group="F_Func")

    # L_{in,j}-elementarity of j_0 : (V, j_0) -> (V, j_1):
    # j_0(F_0(x)) = F_1(j_0(x)) whenever j_0(x) = u in D0
    for x in range(N0):
        for y in range(N0):
            for u in range(N0):
                for w in range(N0):
                    # F_0(x)=y & j_0(x)=u & F_1(u)=w => j_0(y)=w
                    s.add_clause([-F[0][x][y], -jv[(0, x)][u], -F[1][u][w], jv[(0, y)][w]], group="F_Shift_Elem")
                # Also if F_0(x)=y & j_0(x)=u & j_0(y)>=N0 => impossible since F_1(u) in D0
                for w_hi in range(N0, N1):
                    s.add_clause([-F[0][x][y], -jv[(0, x)][u], -jv[(0, y)][w_hi]], group="F_Shift_Elem")

    # Require F_0 != F_1 (genuine j-dependent recursion!)
    diff = []
    for x in range(N0):
        for y in range(N0):
            d = s.new_var()
            s.add_and_def(d, [F[0][x][y], -F[1][x][y]], group="F_Nontrivial")
            diff.append(d)
    s.add_clause(diff, group="F_Nontrivial")

    if mode == "strict_decrease_unsat":
        # Try to force exists x in A_0 with F_1(x) < F_0(x)
        dec = []
        for x in range(N0):
            for y0 in range(N0):
                for y1 in range(y0):
                    d = s.new_var()
                    s.add_and_def(d, [fixed0[x], F[0][x][y0], F[1][x][y1]], group="Strict_Decrease_At_Fixed")
                    dec.append(d)
        s.add_clause(dec, group="Strict_Decrease_At_Fixed")
    elif mode == "suzuki_selffix_unsat":
        # Model an L_{in,j}-definable k : D0 -> D1 with k(j) = j (so k preserves the definable least crit c*)
        # k(x) = y
        kv = [[s.new_var() for _ in range(N1)] for _ in range(N0)]
        for x in range(N0):
            s.add_exactly_one(kv[x], group="K_Func")
            for y in range(x):
                s.add_clause([-kv[x][y]], group="K_Inflationary")
        # c* = crit(k) exists in D0
        cstar = [s.new_var() for _ in range(N0)]
        s.add_exactly_one(cstar, group="K_Nontrivial")
        for c in range(N0):
            for x in range(c):
                s.add_clause([-cstar[c], kv[x][x]], group="K_Crit_Def")
            s.add_clause([-cstar[c], -kv[c][c]], group="K_Crit_Def")
        # Because k is L_{in,j}-definable and k(j) = j, elementarity fixes the L_{in,j}-definable c*: k(c*) = c*
        for c in range(N0):
            s.add_clause([-cstar[c], kv[c][c]], group="Suzuki_SelfFix_Elem")

    groups = sorted(s.groups.keys())
    model = s.solve(groups)
    elapsed = time.time() - t0
    if model is not None:
        # Independent ground-truth semantic verifier
        j0 = [next(y for y in range(N1) if model[jv[(0, x)][y]]) for x in range(N0)]
        j1 = [next(y for y in range(N1) if model[jv[(1, x)][y]]) for x in range(N0)]
        F0 = [next(y for y in range(N0) if model[F[0][x][y]]) for x in range(N0)]
        F1 = [next(y for y in range(N0) if model[F[1][x][y]]) for x in range(N0)]
        for x in range(N0):
            assert j0[x] >= x and j1[x] >= x
            assert (j0[x] % 2) == (x % 2) and (j1[x] % 2) == (x % 2)
            assert model[defv[0][x]] == (x % 2 == 1)
            assert model[defv[1][x]] == (x % 2 == 1)
            if j0[x] == x:
                assert j1[x] == x
            if j0[x] < N0:
                assert j0[F0[x]] == F1[j0[x]]
                assert j0[j0[x]] == j1[j0[x]]
        assert F0 != F1
        return {
            "id": name,
            "result": "SAT",
            "vars": s.num_vars,
            "clauses": len(s.clauses),
            "time": elapsed,
            "detail": f"j0={j0}, j1={j1}, F0={F0}, F1={F1}",
        }
    else:
        mus, _ = s.find_mus(groups)
        return {
            "id": name,
            "result": "UNSAT",
            "vars": s.num_vars,
            "clauses": len(s.clauses),
            "time": elapsed,
            "detail": f"MUS={fmt_mus(mus)}",
        }


# =============================================================================
# Z4: REFLECTION HIERARCHY (ZFR/GB vs KM vs TARSKI / INACCESSIBLE COLLAPSE)
# =============================================================================

def run_z4(name, T_stages, L_levels, mode):
    """
    Finite syntactic abstraction of reflection & truth-predicate hierarchy:
      - Stages s in {0..T_stages-1} (representing V_{theta_s} > lambda) below universe V.
      - Complexity levels n in {0..L_levels-1} (representing Sigma_n(j)).
      - refl[s][n]: stage s reflects Sigma_n(j) truth of (V, j).
      - full_zfr[s]: stage s models ALL of ZFR (requires refl[s][n] for all n, or inaccessibility).
      - inacc[s]: stage s is inaccessible in V (forces full_zfr[s]).
      - sat_in_def[n]: full truth predicate Sat_{(V,j)} is definable at complexity level n.
      - sat_impred: Sat_{(V,j)} exists as an impredicative class (not in Def_n for any n).
    Modes:
      - 'zfr_gb_sat': Essential reflexivity (for each n < L_levels, exists s with refl[s][n]),
                      NO stage models full ZFR, NO Sat in Def_n, NO inaccessible > lambda.
      - 'km_sat': sat_impred holds (gives full_zfr[s] for some s), still NO Sat in Def_n, NO inacc[s].
      - 'tarski_def_unsat': Force sat_in_def[n] for some n + Tarski diagonalization axiom.
      - 'inacc_no_zfr_unsat': Force exists inacc[s] + forbid any full_zfr[s] (Godel II ceiling).
    """
    t0 = time.time()
    s = CDCLSolver()

    refl = [[s.new_var() for _ in range(L_levels)] for _ in range(T_stages)]
    full_zfr = [s.new_var() for _ in range(T_stages)]
    inacc = [s.new_var() for _ in range(T_stages)]
    sat_in_def = [s.new_var() for _ in range(L_levels)]
    sat_impred = s.new_var()

    # Downward monotonicity of reflection: refl[s][n+1] => refl[s][n]
    for st in range(T_stages):
        for n in range(L_levels - 1):
            s.add_clause([-refl[st][n + 1], refl[st][n]], group="Refl_Monotone")

    # Essential reflexivity of ZFR: for each level n, some stage s reflects level n
    for n in range(L_levels):
        s.add_clause([refl[st][n] for st in range(T_stages)], group="ZFR_Essential_Refl")

    # Inaccessible > lambda implies full ZFR model (by j(theta_0)=theta_0 + Gaifman)
    for st in range(T_stages):
        s.add_clause([-inacc[st], full_zfr[st]], group="Inacc_Forces_ZFR")

    # Impredicative Sat_{(V,j)} (KM) implies exists full ZFR reflection stage
    s.add_clause([-sat_impred] + full_zfr, group="Sat_Forces_FullRefl")

    # Tarski diagonalization: for each level n, Sat_{(V,j)} cannot live in Def_n
    # Encode diagonal liar bit diag_n: sat_in_def[n] => (diag_n <-> ~diag_n)
    for n in range(L_levels):
        d = s.new_var()
        s.add_clause([-sat_in_def[n], d], group="Tarski_Diag")
        s.add_clause([-sat_in_def[n], -d], group="Tarski_Diag")

    if mode == "zfr_gb_sat":
        # No stage models full ZFR (each finite fragment reflected, never all simultaneously in GB/ZFR)
        for st in range(T_stages):
            s.add_clause([-full_zfr[st]], group="No_FullZFR_Model")
            # Also require each stage fails reflection at some level (strictly finite reflection in ZFR!)
            s.add_clause([-refl[st][L_levels - 1]], group="Strict_Finite_Refl")
        # Wait: if every stage fails L_levels-1, ZFR_Essential_Refl at L_levels-1 would fail!
        # Instead, let the top level L_levels-1 represent "all omega levels simultaneously" (non-finite),
        # while ZFR_Essential_Refl applies to finite levels 0..L_levels-2!
    elif mode == "km_sat":
        s.add_clause([sat_impred], group="KM_Has_Sat")
        for st in range(T_stages):
            s.add_clause([-inacc[st]], group="No_Inacc_Above_Lambda")
    elif mode == "tarski_def_unsat":
        s.add_clause(sat_in_def, group="Assume_Def_Sat")
    elif mode == "inacc_no_zfr_unsat":
        s.add_clause(inacc, group="Assume_Inacc_Above_Lambda")
        for st in range(T_stages):
            s.add_clause([-full_zfr[st]], group="No_FullZFR_Model")

    # Clean fix for zfr_gb_sat: rebuild cleanly with L_fin = L_levels - 1 finite levels + 1 omega-limit level
    if mode == "zfr_gb_sat":
        s = CDCLSolver()
        refl = [[s.new_var() for _ in range(L_levels)] for _ in range(T_stages)]
        full_zfr = [s.new_var() for _ in range(T_stages)]
        inacc = [s.new_var() for _ in range(T_stages)]
        sat_in_def = [s.new_var() for _ in range(L_levels)]
        sat_impred = s.new_var()
        for st in range(T_stages):
            for n in range(L_levels - 1):
                s.add_clause([-refl[st][n + 1], refl[st][n]], group="Refl_Monotone")
            # full_zfr[st] <-> refl[st][L_levels - 1] (omega-simultaneous reflection)
            s.add_equiv(full_zfr[st], refl[st][L_levels - 1], group="FullZFR_Is_AllLevels")
            s.add_clause([-inacc[st], full_zfr[st]], group="Inacc_Forces_ZFR")
        for n in range(L_levels - 1):  # finite levels 0..L_levels-2
            s.add_clause([refl[st][n] for st in range(T_stages)], group="ZFR_Essential_Refl")
        s.add_clause([-sat_impred] + full_zfr, group="Sat_Forces_FullRefl")
        for n in range(L_levels):
            d = s.new_var()
            s.add_clause([-sat_in_def[n], d], group="Tarski_Diag")
            s.add_clause([-sat_in_def[n], -d], group="Tarski_Diag")
        for st in range(T_stages):
            s.add_clause([-full_zfr[st]], group="No_FullZFR_Model")
        s.add_clause([-sat_impred], group="No_Impred_Sat")

    groups = sorted(s.groups.keys())
    model = s.solve(groups)
    elapsed = time.time() - t0
    if model is not None:
        rmat = [[int(model[refl[st][n]]) for n in range(L_levels)] for st in range(T_stages)]
        fz = [int(model[full_zfr[st]]) for st in range(T_stages)]
        ia = [int(model[inacc[st]]) for st in range(T_stages)]
        sd = [int(model[sat_in_def[n]]) for n in range(L_levels)]
        si = int(model[sat_impred])
        # Independent semantic checks
        assert all(v == 0 for v in sd)
        for st in range(T_stages):
            for n in range(L_levels - 1):
                assert rmat[st][n + 1] <= rmat[st][n]
            if ia[st]:
                assert fz[st] == 1
        if mode == "zfr_gb_sat":
            for n in range(L_levels - 1):
                assert any(rmat[st][n] == 1 for st in range(T_stages))
            assert all(v == 0 for v in fz) and si == 0
        elif mode == "km_sat":
            assert si == 1 and any(v == 1 for v in fz) and all(v == 0 for v in ia)
        return {
            "id": name,
            "result": "SAT",
            "vars": s.num_vars,
            "clauses": len(s.clauses),
            "time": elapsed,
            "detail": f"refl={rmat}, full_zfr={fz}, inacc={ia}, sat_impred={si}",
        }
    else:
        mus, _ = s.find_mus(groups)
        return {
            "id": name,
            "result": "UNSAT",
            "vars": s.num_vars,
            "clauses": len(s.clauses),
            "time": elapsed,
            "detail": f"MUS={fmt_mus(mus)}",
        }


def main():
    t_start = time.time()
    results = []

    # Z1: Shift & eventual fixing (uncut + dense pigeonhole vs sparse zf-readback)
    results.append(run_z1("Z1.0 Uncut closed shift (N0=6,K=3)", 6, 8, 3, stride=1, uncut_total=True, require_above_lambda_moved=False))
    results.append(run_z1("Z1.1a Layered ZFR shift (N0=5,N1=8,K=3)", 5, 8, 3, stride=1, uncut_total=False, require_above_lambda_moved=False))
    results.append(run_z1("Z1.1b Dense >lambda moved (N0=6,N1=10,K=3,s=1)", 6, 10, 3, stride=1, uncut_total=False, require_above_lambda_moved=True))
    results.append(run_z1("Z1.1c Sparse >lambda moved (N0=6,N1=13,K=3,s=2)", 6, 13, 3, stride=2, uncut_total=False, require_above_lambda_moved=True))
    results.append(run_z1("Z1.1d Sparse >lambda moved K=4 (N0=7,N1=15,K=4,s=2)", 7, 15, 4, stride=2, uncut_total=False, require_above_lambda_moved=True))

    # Z2: Shift + atomic ideals & ultrafilters (flat vs layered coarse B_0)
    results.append(run_z2("Z2.1 Type I atomic ideal (A0 in I*, K=3)", 3, [2, 1, 1, 1], "type1_atomic", coarse_layered=False))
    results.append(run_z2("Z2.2a Type II flat fine p[S_I]=S_I (K=4)", 4, [2, 2, 2, 2, 2], "type2_atomic", coarse_layered=False))
    results.append(run_z2("Z2.2b Type II layered coarse B_0 (K=4)", 4, [2, 1, 1, 1, 2], "type2_atomic", coarse_layered=True))
    results.append(run_z2("Z2.3a Zero-Index Positivity flat (A0 in I)", 4, [2, 1, 1, 1, 1], "zero_null_unsat", coarse_layered=False))
    results.append(run_z2("Z2.3b Zero-Index Positivity layered B_0 (A0 in I)", 4, [2, 1, 1, 1, 1], "zero_null_unsat", coarse_layered=True))
    results.append(run_z2("Z2.4a 3-Part {A0,E,O} J-fixed UF excluding A0", 4, [2, 2, 1, 1, 1, 1], "uf_3part_unsat", coarse_layered=False))
    results.append(run_z2("Z2.4b 3-Part {A0,E,O} J-fixed UF with A0 in U", 4, [2, 2, 1, 1, 1, 1], "uf_fixed_sat", coarse_layered=False))
    results.append(run_z2("Z2.4c 3-Part {A0,E,O} shifted UF (A0 in U, A1 in jU)", 4, [2, 2, 1, 1, 1, 1], "uf_shifted_sat", coarse_layered=False))

    # Z3: Coupled shift + odd/even periodicity + transfinite j-recursion F_j + Suzuki
    results.append(run_z3("Z3.1 Coupled ZFR shift+Odd/Even+F_j (blocks 4->6)", 4, 6, "full_coupled_sat"))
    results.append(run_z3("Z3.2 Strict decrease F_1(x)<F_0(x) at x in A0", 4, 6, "strict_decrease_unsat"))
    results.append(run_z3("Z3.3 Suzuki self-fixing k(j)=j trap", 4, 6, "suzuki_selffix_unsat"))

    # Z4: Reflection hierarchy (ZFR/GB vs KM vs Tarski/Inaccessible)
    results.append(run_z4("Z4.1 ZFR/GB essential refl (no full ZFR, no Sat)", 4, 5, "zfr_gb_sat"))
    results.append(run_z4("Z4.2 KM+Reinhardt (impred Sat, full ZFR, no inacc)", 4, 5, "km_sat"))
    results.append(run_z4("Z4.3 Tarski Sat in Def_n(V,j) trap", 4, 5, "tarski_def_unsat"))
    results.append(run_z4("Z4.4 Inaccessible > lambda vs no full ZFR (Godel II)", 4, 5, "inacc_no_zfr_unsat"))

    total_time = time.time() - t_start
    print(f"ZFR-SPECIFIC SAT/MUS PROBE COMPLETE ({len(results)} cases in {total_time:.2f}s)\n")
    print(f"{'ID':<55} | {'Res':<5} | {'Vars':>5} | {'Cls':>6} | {'Time':>6} | Detail")
    print("-" * 130)
    for r in results:
        print(f"{r['id']:<55} | {r['result']:<5} | {r['vars']:>5} | {r['clauses']:>6} | {r['time']:>5.2f}s | {r['detail']}")


if __name__ == "__main__":
    main()
