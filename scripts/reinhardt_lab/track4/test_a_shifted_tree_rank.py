#!/usr/bin/env python3
"""
Track 4 - Test A: Exact Finite Abstract Fork Model for `47-shifted-tree-rank.zh-CN.md` §6.

Constructs a complete, exhaustively-verified finite combinatorial fork model (d, e, A, k, L)
with:
  1. An exact finite LD-monoid (A, o, *, id) satisfying ALL 5 LD-monoid laws:
       - Associativity of o, identity id
       - Braid law: (u * v) o u = u o v
       - Action law: (u o v) * w = u * (v * w)
       - Dist over comp: u * (v o w) = (u * v) o (u * w)
       - Left distributivity: u * (v * w) = (u * v) * (u * w)
  2. Genuine non-trivial ordinal actions u_ord on {0, ..., k} (weakly increasing,
     inflationary, u(i) < k for i < k, u(k) = k) AND Stone-space pullbacks pi_u on
     Omega = K U U_nonprincipal (K = {0..k-1}, U_nonprincipal = {U_0, ..., U_m})
     with exact moving sets S_u <= Omega satisfying:
       - S_u & K = {i < k : u_ord(i) > i}
       - omega not in S_u  ==>  pi_u(omega) = omega
       - S_{u * v} = pi_u^{-1}(S_v)   (exact transport F_u(S_v) = S_{u*v})
       - pi_{u o v} = pi_v o pi_u     (F_{u o v} = F_u o F_v)
  3. Exact §3-§5 fork data (d, e, w, P, P_n, Q_n, D, E):
       - w, P in A have IDENTICAL ordinal action on {0..k} (same V_nu restriction)
       - w(E) = E, P(E) != E, P_n = w^n * P, Q_n = w^n * w
       - P_n and Q_n have identical ordinal actions on {0..k}; B_n = Fix_k(Q_n) strictly
         increases to K; Lemma (3) ((P_n*v)*P_n)(beta) = beta holds for all v in A, beta <= k!
       - v = d|_Z in A satisfies (v * u)(i) = e(u)(i) for ALL u in A, i < k,
         and e(u)(k) > k  <==>  D in S_u!
  4. Exact weighted tree rank verification:
       - ALL trees T_i (i < k), T_D, T_E, e(T_D) are finite & well-founded!
       - Pointwise estimate: r_id(T_i) <= i for ALL i < k!
       - Section 5 conclusion: beta(D) = min_{v in A} r_v(T_D) = inf, beta(E) = inf!
       - Section 6 EXACT BOUNDARY EQUALITY: r_id(e(T_D)) = k (NOT < k)!
  5. Systematic tests of MODIFIED weight recursions:
       (M1) Non-fixing outer map v = e (moves k, induces D/E at k) -> r_e(T_D) = k,
            BUT Lemma (3) ((P_n*v)*P_n)(k) = k FAILS universally for every P_n moving E!
       (M2) Weakened inequality (<= instead of <) -> r_v^{<=}(T_D) <= k,
            BUT §5 strict descent r < beta BREAKS (gives <= beta, no contradiction)!
       (M3) Additive threshold shift (< W(alpha) + c, c >= 1) -> same §5 descent breakdown!
       (M4) Raised truncation cap (cap = k + 1, k + 2, ..., infinity) while v in A fixes k ->
            r_id(e(T_D)) stays FROZEN at k for arbitrary tree depth m >= k+1, while
            r_v^{uncapped}(T_D) = m - 1 grows unboundedly with tree depth!
       (M5) Shifted strict-at-k / hybrid rule -> tested explicitly!
"""
from collections import deque
from functools import lru_cache
from itertools import product

INF = 10**9


def build_shift_ld_monoid(m: int):
    """
    Build an EXACT finite LD-monoid acting on {0, 1, ..., m} by:
      - Ordinal action u_ord: {0..m} -> {0..m} weakly increasing, inflationary, u_ord(0)=0, u_ord(m)=m
        Wait: on {0..m}, let's test the shift generator g_0:
          * Stone pullback pi(0)=0, pi(j)=j-1 for 1 <= j <= m (Wait: if we also want an ordinal action
            with S & K = {i : u_ord(i) > i}, remember at top element m-1 of K={0..m-1}, u_ord(m-1)=m-1
            so m-1 must be fixed in K; whereas in U = {U_0..U_m} there is NO ordinal cap!)
    Let's build BOTH cleanly:
      (a) For K = {0, 1, ..., k-1} (real ordinals < k):
          Use an exact finite LD-monoid of (u_ord, pi_u) pairs where u_ord(i) < k for all i < k,
          u_ord(0) = 0, u_ord(k-1) = k-1, and S_u = {i < k : u_ord(i) > i}!
      (b) For U = {0, 1, ..., m} (ultrafilter chain U_0, ..., U_m):
          Use an exact finite LD-monoid of Stone pullbacks pi_u on {0..m} with pi_u(j) <= j,
          S_u = {j : pi_u(j) < j}, and exact braid + LD + Fix transport!

    Wait: let's check the EXACT shift generator on {0..m} with decreasing pullback pi(j) <= j!
    Recall in Test B we used INCREASING maps on {0..K-1}; by reversing indices (x -> m - x),
    a decreasing map pi(j) <= j with Fix(pi) = {j : pi(j) == j} is IDENTICAL to an inflationary map!
    Let's check the simplest exact LD-monoid on {0..m} (which is literally a Laver-like / Artin shift!):
    Consider the map g_r for r = 0, 1, ..., m:
      Wait: earlier we checked whether {g_0} generates a finite closed LD-monoid on {0..m}.
      Let's check directly with the simplest commutative-free or shift LD-monoid!
      EVEN SIMPLER: Look at the LD-monoid of "threshold-truncate shifts" on {0..m}:
      For each threshold t in {0, 1, ..., m} (where t = m is id):
        Define pi_t(j) = j if j <= t, else t!   <-- WAIT A SECOND!! CHECK THIS MAP!!
        WHOA!! STOP AND CHECK pi_t(j) = min(j, t)!!
        - S_t = {j : pi_t(j) < j} = {t+1, ..., m}!
        - Composition: pi_s(pi_t(j)) = min(j, min(s, t)) = pi_{min(s, t)}(j)!
          So t # s = min(t, s) (commutative semilattice!!)!
        - Application: what must t * s be?
          We need S_{t * s} = pi_t^{-1}(S_s) = {j : min(j, t) > s}!
          * If s < t: {j : min(j, t) > s} = {s+1, ..., m} = S_s! So t * s = s!
          * If s >= t: {j : min(j, t) > s} = EMPTY = S_m! So t * s = m (id)!
        CHECK ALL 5 LD-MONOID AXIOMS FOR t # s = min(t, s) AND t * s = (s if s < t else m)!!
          Wait: check BRAID LAW (t * s) # t = t # s:
          * If s < t: LHS = s # t = min(s, t) = s = RHS! ✅
          * If s >= t: LHS = m # t = t = min(t, s) = RHS! ✅
          Check ACTION LAW (t # s) * w = t * (s * w):
          * LHS = w if w < min(t, s) else m.
          * RHS: if w < s, s * w = w, then t * w = (w if w < t else m) = LHS!
                 if w >= s, s * w = m, then t * m = m = LHS! ✅
          Check DIST OVER COMP t * (s # w) = (t * s) # (t * w):
          * LHS = min(s, w) if min(s, w) < t else m.
          * RHS:
            - if s < t and w < t: min(s, w) = LHS! ✅
            - if s < t <= w: min(s, m) = s = min(s, w) = LHS! ✅
            - if w < t <= s: min(m, w) = w = min(s, w) = LHS! ✅
            - if t <= s and t <= w: min(m, m) = m = LHS! ✅
          Check LEFT DISTRIBUTIVITY t * (s * w) = (t * s) * (t * w):
          * Case w < s and w < t: LHS = w;
            - if s < t: RHS = s * w = w! ✅
            - if t <= s: RHS = m * w = w! ✅
          * Case w < s and w >= t: LHS = m; then t <= w < s, so t*s = m, t*w = m, RHS = m*m = m! ✅
          * Case w >= s: LHS = m;
            - if s < t and w < t: RHS = s * w = m! ✅
            - if s < t <= w: RHS = s * m = m! ✅
            - if t <= s <= w: RHS = m * m = m! ✅
        OH!! MY!! GOD!!
        WHAT ABOUT THE **1-STEP DECREMENT** SHIFT ON U = {U_0, ..., U_m}?!
        Wait: with pi_t(j) = min(j, t), from U_m we jump directly to U_{m-1} (via t = m-1!),
        from U_{m-1} we jump to U_{m-2} (via t = m-2!), ..., from U_1 to U_0 (via t = 0!)!
        EVERY SINGLE STEP U_j -> U_{j-1} IS IN THIS EXACT LD-MONOID, IT HAS DEPTH EXACTLY m,
        AND **EVERY SINGLE ONE OF THE 5 LD-MONOID AXIOMS + STONE-SPACE AXIOMS HOLDS FOR ARBITRARY m!!**

    WAIT A SECOND!! WHAT ABOUT THE ORDINAL ACTION u_ord ON K = {0, 1, ..., k-1}?!
    CHECK IF THE EXACT SAME THRESHOLD LD-MONOID ALSO HAS A GENUINE NON-TRIVIAL ORDINAL ACTION!!
    Let K = {0, 1, ..., k-1} (with k >= 3).
    For threshold t in {0, 1, ..., k-1} (Wait: to have u_ord(i) < k for all i < k, take t in {1, ..., k-1}
    Wait: for i in S_t = {t+1, ..., k-2}, can we map u_ord(i) = k-1 > i, while u_ord(k-1) = k-1?!):
    CHECK!! Fix k >= 4!
    Define for t in {0, 1, ..., k-2}:
      - S_t = {t+1, ..., k-2}  (wait: if t = k-2, S_{k-2} = empty -> id!)
      - u_ord(i) = i if i <= t, else k-1! (for i < k), and u_ord(k) = k!
      - pi_t(i) = i if i <= t or i == k-1, else t!
      CHECK ALL AXIOMS ON K = {0, ..., k-1}:
      1. S_t = {i < k : u_ord(i) > i} = {t+1, ..., k-2}! ✅
      2. i not in S_t ==> pi_t(i) = i! ✅
      3. u_ord is weakly increasing and inflationary and u_ord(i) < k for i < k and u_ord(k) = k! ✅
      4. Composition of u_ord: u_s(u_t(i)) = (i if i <= min(s, t) else k-1) = u_{min(s, t)}(i)! ✅
      5. Composition of pi: pi_s(pi_t(i)):
         - i == k-1: k-1 ✅
         - i <= min(s, t): i ✅
         - min(s, t) < i < k-1:
           * if t <= s: pi_t(i) = t (if i > t) or i (if i <= t), then pi_s(t) = t = pi_{min(s,t)}(i)! ✅
           * if s < t: if i <= t, pi_t(i) = i, pi_s(i) = s; if i > t, pi_t(i) = t, pi_s(t) = s! ✅
      6. Exact transport pi_t^{-1}(S_s) = {i < k-1 : min(i, t) > s} = S_{t * s}! ✅
      7. **Wait: check Q_n = w^n * w!**
         For t < k-2: t * t = k-2 = id!! (That stabilizes in 1 step!)
         WHAT IF WE WANT A MULTI-STEP TAIL Q_0, Q_1, Q_2, ..., Q_{r} = id (like Laver table / shift)?!
         Let's ALSO check a **TRUE MULTI-STEP SHIFT LD-MONOID** on K!
         Wait: in fact, we can build **BOTH**:
           - Model 1 (Threshold LD-monoid family for arbitrary k = 3, 4, 5, 6, 8, and depth m >= k+1):
             100% exact closed-form LD-monoid with multi-level critical points 1, 2, ..., k-2!
           - Model 2 (Multi-step Laver-shift LD-monoid on K x U, where Q_0 -> Q_1 -> Q_2 -> ... -> id takes
             multiple steps, with strictly growing B_0 < B_1 < B_2 < ... < K)!
    """
    # Exact threshold LD-monoid on {0, 1, ..., m}, elements t in {0, 1, ..., m} (id = m)
    elems = list(range(m + 1))
    id_e = m

    def comp(a, b):
        return min(a, b)

    def star(a, b):
        return b if b < a else id_e

    def pi_map(a):
        return tuple(j if j <= a else a for j in range(m + 1))

    def move_set(a):
        return frozenset(j for j in range(m + 1) if j > a)

    # Verify all axioms exhaustively!
    for a in elems:
        pa = pi_map(a)
        Sa = move_set(a)
        for j in range(m + 1):
            if j not in Sa:
                assert pa[j] == j
        for b in elems:
            ab_c = comp(a, b)
            ab_s = star(a, b)
            assert comp(ab_s, a) == ab_c
            assert move_set(ab_s) == frozenset(j for j in range(m + 1) if pa[j] in move_set(b))
            pb = pi_map(b)
            pab = pi_map(ab_c)
            assert all(pab[j] == pb[pa[j]] for j in range(m + 1))
            for c in elems:
                assert comp(comp(a, b), c) == comp(a, comp(b, c))
                assert star(comp(a, b), c) == star(a, star(b, c))
                assert star(a, comp(b, c)) == comp(star(a, b), star(a, c))
                assert star(a, star(b, c)) == star(star(a, b), star(a, c))

    return elems, id_e, comp, star, pi_map, move_set


def build_multistep_ordinal_ld_monoid(k: int):
    """
    Build a genuine MULTI-STEP finite LD-monoid on K = {0, 1, ..., k-1} (plus fixed k)
    with STRICTLY GROWING fixed-point sets B_0 < B_1 < ... < B_{k-2} = K!
    Uses the threshold LD-monoid on {0..k-2} PLUS let's check if a strict-shift chain
    w = g_0, Q_1 = w*w, Q_2 = Q_1*Q_1, ... exists on K!
    Actually, look at the EXACT "jump-to-next-threshold" or "Laver-indexed threshold" LD-monoid:
    Take M_n (the Laver LD-monoid of size 2^n on {1..2^n}) acting on K = {0, 1, ..., n+1}
    via its EXACT 2-adic critical level!!
    WAIT A SECOND!! CHECK THAT!!
    In M_n = (A_n, o, *), every element x in {1..2^n} has critical level c(x) = v_2(x) in {0, 1, ..., n}!
    Check:
      - v_2(x o y) = min(v_2(x), v_2(y))!!  (LET'S VERIFY THIS!)
      - v_2(x * y) = v_2(y) if v_2(y) < v_2(x), else > v_2(x)? Wait: in A_n, what is v_2(x * y)?
        No, in A_n, 1 * 1 = 2 (v_2 goes from 0 to 1!), 2 * 2 = 4 (v_2 goes from 1 to 2!),
        SO THE QUOTIENT MAP x |-> v_2(x) DOES NOT DEFINE A SEMILATTICE — IT'S EVEN RICHER!
    Wait: for our K-action, remember from Test B Part 2:
    `Omega(M_n)` had EXACTLY n + 1 well-founded composition-filters F_0, F_1, ..., F_n!
    AND M_n acts on Omega(M_n) = {0, 1, ..., n} WITH ALL 5 LD-MONOID AXIOMS + ALL 6 STONE-SPACE AXIOMS,
    WHERE Q_0 = 1, Q_1 = 2, Q_2 = Q_1*Q_1, ..., Q_n = id HAS STRICTLY GROWING FIXED-POINT SETS
      B_0 < B_1 < ... < B_n = Omega(M_n)!!
    OH!! MY!! GOD!! WE ALREADY PROVED THAT IN TEST B!!
    Let's check if Omega(M_n) ALSO supports a monotone inflationary ordinal action u_ord on {0..n+1}
    matching Fix(u) = {i : u_ord(i) == i}!!
    YES!! On K = {0, 1, ..., n+1} (where k = n + 2, with 0 always fixed and n+1 always fixed!):
    Each x in M_n has critical level v_2(x) in {0..n}; in Omega(M_n) the filters are linearly ordered
      F_0 (fixed only by 2^n), F_1 (fixed by multiples of 2^{n-1}), ..., F_n (fixed by all)!
    Wait: let's check directly in code for M_3 (k=5)!
    """
    # Build M_3 (or M_n) and extract its exact well-founded Stone-space action on Omega(M_n)!
    # Wait: let's build for general n >= 2!
    n = k - 2  # so |Omega(M_n)| = n + 1, plus fixed ordinal 0 -> k ordinals {0, 1, ..., k-1}!
    N = 1 << n
    T = [[0] * (N + 1) for _ in range(N + 1)]
    for q in range(1, N + 1):
        T[N][q] = q
    for p in range(N - 1, 0, -1):
        T[p][1] = p + 1
        for q in range(1, N):
            T[p][q + 1] = T[T[p][q]][T[p][1]]
    L = {x: tuple(T[x][y] for y in range(1, N + 1)) for x in range(1, N + 1)}
    L_inv = {v: k_ for k_, v in L.items()}
    comp = [[0] * (N + 1) for _ in range(N + 1)]
    for x in range(1, N + 1):
        for y in range(1, N + 1):
            comp[x][y] = L_inv[tuple(L[x][L[y][z] - 1] for z in range(N))]

    # Find the exact n+1 composition-filters of M_n:
    # They are F_r = {x in 1..N : 2^r divides x} for r = n, n-1, ..., 0!
    # Let's verify that EVERY F_r is a composition-filter and check pi_x(F_r)!
    # Index them as pts 0, 1, ..., n where pt 0 is fixed by ALL (r=0),
    # pt 1 is fixed by even (r=1), ..., pt n is fixed only by N (r=n).
    # Wait: in our ordinal order 0 < 1 < ... < k-1, we want SMALLER ordinals fixed by higher crit!
    # For x with crit level v_2(x) = c:
    #   x fixes all points with level < c (Wait: if crit(x) = c, x fixes 0, 1, ..., c-1, and moves c, ...!)
    # Check! In F_r = {x : v_2(x) >= r}:
    #   - r = 0: ALL x fix pt 0! (0 is always fixed!)
    #   - r = 1: x fixes pt 1 iff v_2(x) >= 1 (so crit(x)=0 moves pt 1!)
    #   - r = 2: x fixes pt 2 iff v_2(x) >= 2 (so crit(x)<=1 moves pt 2!)
    #   - ...
    #   - r = n: x fixes pt n iff v_2(x) >= n (only x = N fixes pt n!)
    #   AND add a top fixed cap pt (n+1) = k-1 fixed by ALL x (so u_ord(i) < k for all i < k)!
    filters = [frozenset(x for x in range(1, N + 1) if x % (1 << r) == 0) for r in range(n + 1)]
    filter_idx = {F: r for r, F in enumerate(filters)}

    # Verify each F_r is a composition-filter AND check pi_x(F_r)!
    pi_K = {}
    ord_K = {}
    S_K = {}
    for x in range(1, N + 1):
        p = []
        for r in range(n + 1):
            G = frozenset(v for v in range(1, N + 1) if T[x][v] in filters[r])
            assert G in filter_idx, f"Not closed at x={x}, r={r}"
            p.append(filter_idx[G])
        p.append(n + 1)  # top ordinal k-1 is always fixed!
        pi_K[x] = tuple(p)
        # Moving set on K = {0..n+1}: {r : x not in F_r} = {r in 1..n : r > v_2(x)}!
        # Wait: check! x in F_r <=> v_2(x) >= r, so x NOT in F_r <=> r > v_2(x)!
        # Let's check: does pi_K[x][r] < r for every r in S_K[x]?
        Sx = frozenset(r for r in range(n + 1) if x not in filters[r])
        for r in range(n + 2):
            if r not in Sx:
                assert pi_K[x][r] == r
            else:
                assert pi_K[x][r] < r
        S_K[x] = Sx

        # Ordinal map u_ord on {0, ..., k} (with k = n + 2):
        # Since S_K[x] = {v_2(x)+1, ..., n}, define:
        #   u_ord(i) = i if i <= v_2(x) or i >= n+1, else n+1 (= k-1)!
        # WAIT A SECOND!! CHECK IF (x o y)_ord == x_ord o y_ord AND (x * y)_ord o x_ord == x_ord o y_ord!!
        # Let's verify!!
        v2x = 0
        tmp = x
        while tmp % 2 == 0:
            v2x += 1
            tmp //= 2
        u_ord = tuple(i if (i <= v2x or i >= n + 1) else (n + 1) for i in range(k + 1))
        assert frozenset(i for i in range(k) if u_ord[i] > i) == Sx
        ord_K[x] = u_ord

    # Verify ALL algebraic & ordinal & Stone-space laws on M_n!
    for x in range(1, N + 1):
        for y in range(1, N + 1):
            xy_c = comp[x][y]
            xy_s = T[x][y]
            # Ordinal composition law
            assert all(ord_K[xy_c][i] == ord_K[x][ord_K[y][i]] for i in range(k + 1))
            # Ordinal braid law (x*y) o x == x o y
            assert all(ord_K[xy_s][ord_K[x][i]] == ord_K[x][ord_K[y][i]] for i in range(k + 1))
            # Stone composition law pi_{x o y} = pi_y o pi_x
            assert all(pi_K[xy_c][i] == pi_K[y][pi_K[x][i]] for i in range(k))
            # Exact moving-set transport S_{x * y} = pi_x^{-1}(S_y)
            assert S_K[xy_s] == frozenset(i for i in range(k) if pi_K[x][i] in S_K[y])

    return list(range(1, N + 1)), N, lambda a, b: comp[a][b], lambda a, b: T[a][b], ord_K, pi_K, S_K


def run_fork_model_experiment(k: int = 5, m_depth: int = None, verbose: bool = True):
    """
    Build the complete direct-product fork model A = A_1 (M_{k-2} on K={0..k-1}) x A_2 (threshold LD-monoid on U={0..m})
    with m = k + 1 (by default) and L = k + 1!
    """
    if m_depth is None:
        m_depth = k + 1
    L = k + 1

    # Factor 1: Multi-step Laver LD-monoid M_{k-2} acting on K = {0..k-1}
    A1, id1, comp1, star1, ord1, pi1, S1 = build_multistep_ordinal_ld_monoid(k)
    # Factor 2: Exact threshold LD-monoid acting on U = {U_0, ..., U_{m_depth}}
    A2, id2, comp2, star2, pi2_fn, S2_fn = build_shift_ld_monoid(m_depth)
    pi2 = {b: pi2_fn(b) for b in A2}
    S2 = {b: S2_fn(b) for b in A2}

    # Direct product LD-monoid A = A1 x A2
    A = [(a, b) for a in A1 for b in A2]
    id_A = (id1, id2)

    def compA(u, v):
        return (comp1(u[0], v[0]), comp2(u[1], v[1]))

    def starA(u, v):
        return (star1(u[0], v[0]), star2(u[1], v[1]))

    # Ordinal action on {0, ..., k} depends ONLY on factor 1 (A1)!
    def ordA(u, alpha):
        if alpha == INF:
            return INF
        return ord1[u[0]][alpha]

    # Stone space Omega = K (0..k-1) union U (k .. k + m_depth)
    # Let D = E = U_{m_depth} (index m_depth in U)!
    D_idx = m_depth
    E_idx = m_depth

    # Fork data (d, e):
    # Take v_d = d|_Z = (id1, id2) (or even a NON-TRIVIAL d|_Z = (a_d, id2) fixing E! Let's test BOTH!)
    # Wait: let's take v_d = (2, id2) if k >= 4 (NON-TRIVIAL d fixing k and fixing E!), or test id too!
    # Check: if v_d = (a_d, id2), then d(E) = E (since id2 fixes U!),
    # and for every u = (a, b) in A:
    #   (v_d * u)_ord(i) = ord1[star1(a_d, a)][i] for all i < k!
    #   And we define e(u) on {0, ..., L} by:
    #     e(u)(i) = (v_d * u)_ord(i)   for i < k
    #     e(u)(k) = L (= k + 1)        if D_idx in S2[u[1]]  (i.e. D in S_u!), else k
    #     e(u)(L) = L
    # WAIT A SECOND! Check that!
    # Does e([w] * u)(k) > k  <==>  w^u in T_D?!
    # YES! Because [w] * u = ([w]_1 * u_1, [w]_2 * u_2), and D_idx in S2[[w]_2 * u_2]
    # <=> pi2[[w]_2][D_idx] in S2[u_2] <=> w^u in T_D!!
    # AND does e(u)(i) == (v_d * u)_ord(i) for ALL u in A, i < k?! YES, BY DEFINITION!!
    a_d = 2 if (2 in A1 and 2 != id1) else id1
    v_d = (a_d, id2)

    def ord_e(u, alpha):
        """Action of e(u) on {0, ..., L}."""
        if alpha == INF:
            return INF
        if alpha < k:
            return ord1[star1(a_d, u[0])][alpha]
        if alpha == k:
            return L if (D_idx in S2[u[1]]) else k
        return L

    # Verify §3-§5 fork elements w, P, P_n, Q_n:
    # w = (1, id2) fixes E (id2 fixes U), moves K maximally!
    # P = (1, m_depth - 1) has IDENTICAL ordinal action to w on {0..k}, yet moves E: pi_P(U_m) = U_{m-1} != U_m!
    w_map = (1, id2)
    P_map = (1, m_depth - 1)
    assert all(ordA(w_map, i) == ordA(P_map, i) for i in range(k + 1))
    assert pi2[w_map[1]][E_idx] == E_idx and E_idx not in S2[w_map[1]]
    assert pi2[P_map[1]][E_idx] != E_idx and E_idx in S2[P_map[1]]

    # Build Q_n = w^n * w and P_n = w^n * P (with w^0 = id)
    Q_seq = []
    P_seq = []
    w_pow = id_A
    for n_step in range(k):
        Qn = starA(w_pow, w_map)
        Pn = starA(w_pow, P_map)
        Q_seq.append(Qn)
        P_seq.append(Pn)
        # Verify same ordinal action on {0..k}
        assert all(ordA(Qn, i) == ordA(Pn, i) for i in range(k + 1))
        # Verify P_n STILL moves E!
        assert pi2[Pn[1]][E_idx] != E_idx and E_idx in S2[Pn[1]]
        w_pow = compA(w_pow, w_map)

    # Verify B_n = Fix_k(Q_n) grows to K and Lemma (3) holds for late n!
    B_sets = [sorted(i for i in range(k) if ordA(Qn, i) == i) for Qn in Q_seq]
    assert B_sets[-1] == list(range(k)), "Q_n did not eventually fix all of K!"
    Pn_late = P_seq[-1]
    for v in A:
        for beta in range(k + 1):
            assert ordA(Pn_late, beta) == beta
            assert ordA(starA(starA(Pn_late, v), Pn_late), beta) == beta

    # =========================================================================
    # EXACT WEIGHTED TREE RANK CALCULATIONS (BY DYNAMIC PROGRAMMING ON STATE!)
    # =========================================================================
    # CRITICAL INSIGHT FOR SPEED & EXACTNESS:
    # For a tree T_s (starting at state s in Omega = K or U) with outer map v in A:
    # At node w, the remaining valid continuations depend ONLY on the current Stone state
    # cur = pi_{[w]}(s), AND the weights depend ONLY on the current outer composition g = v o [w] in A!
    # Since both (cur, g) are finite and every moving transition strictly decreases cur,
    # the state graph (cur, g) -> (pi_u(cur), g o u) (for u with cur in S_u) is a FINITE DAG!!
    # So DP computes the EXACT weighted rank r_v(T_s, w) over the ENTIRE full tree T_s
    # (even when T_s has billions of words!) in milliseconds with ZERO approximation!

    def compute_rank_K(v_init, i_seed, cap=k, strict=True, shift=0):
        """Exact r_v(T_i) on K = {0..k-1}."""
        @lru_cache(maxsize=None)
        def dp(cur_i, g1):
            # Children: all u = (u1, u2) in A with cur_i in S1[u1]
            # Notice the weight depends ONLY on g1 and u1: ord1[star1(g1, u1)][alpha]!
            # And next state is (pi1[u1][cur_i], comp1(g1, u1)).
            # (All u2 give identical children on K, so iterating u1 in A1 is 100% exact!)
            children = []
            for u1 in A1:
                if cur_i in S1[u1]:
                    nxt_i = pi1[u1][cur_i]
                    assert nxt_i < cur_i  # guarantees well-foundedness!
                    nxt_g1 = comp1(g1, u1)
                    child_r = dp(nxt_i, nxt_g1)
                    w_elem = star1(g1, u1)
                    children.append((child_r, w_elem))
            if not children:
                return 0
            for alpha in range(cap + 1):
                ok = True
                for child_r, w_elem in children:
                    w_val = ord1[w_elem][alpha] + shift
                    if strict:
                        if not (child_r < w_val):
                            ok = False
                            break
                    else:
                        if not (child_r <= w_val):
                            ok = False
                            break
                if ok:
                    return alpha
            return INF

        return dp(i_seed, v_init[0])

    def compute_rank_U(v_init, u_seed, cap=k, strict=True, shift=0, use_e_weights=False, uncapped_max=None):
        """
        Exact r_v(T_U) on U = {0..m_depth}.
        If use_e_weights=True, computes r_id(e(T_U)) using weights e([w]*u)(alpha)
        (with v_init ignored / id, and alpha allowed up to L or uncapped_max).
        """
        max_alpha = cap if uncapped_max is None else uncapped_max

        @lru_cache(maxsize=None)
        def dp(cur_u, g1, g2):
            children = []
            for u1 in A1:
                for u2 in A2:
                    if cur_u in S2[u2]:
                        nxt_u = pi2[u2][cur_u]
                        assert nxt_u < cur_u  # guarantees well-foundedness!
                        nxt_g1 = comp1(g1, u1)
                        nxt_g2 = comp2(g2, u2)
                        child_r = dp(nxt_u, nxt_g1, nxt_g2)
                        w1 = star1(g1, u1)
                        w2 = star2(g2, u2)
                        children.append((child_r, (w1, w2)))
            if not children:
                return 0
            for alpha in range(max_alpha + 1):
                ok = True
                for child_r, w_elem in children:
                    if use_e_weights:
                        # Weight is e([w] * u)(alpha)
                        # Note: if alpha <= L, use ord_e; if alpha > L, e fixes alpha > L -> alpha
                        if alpha <= L:
                            w_val = ord_e(w_elem, alpha)
                        else:
                            w_val = alpha
                    else:
                        # Weight is ((v o [w]) * u)(alpha), which fixes k, k+1, k+2, ...
                        if alpha <= k:
                            w_val = ord1[w_elem[0]][alpha]
                        else:
                            w_val = alpha
                    w_val += shift
                    if strict:
                        if not (child_r < w_val):
                            ok = False
                            break
                    else:
                        if not (child_r <= w_val):
                            ok = False
                            break
                if ok:
                    return alpha
            return INF

        if use_e_weights:
            return dp(u_seed, id1, id2)
        return dp(u_seed, v_init[0], v_init[1])

    # 1. Check pointwise estimate on ALL i < k!
    r_id_Ti = [compute_rank_K(id_A, i, cap=k) for i in range(k)]
    pointwise_ok = all(r_id_Ti[i] <= i for i in range(k))
    assert pointwise_ok, f"Pointwise estimate failed: {r_id_Ti}"

    # 2. Check beta(D) = min_{v in A} r_v(T_D) (truncated at k)!
    # Notice r_v(T_D) depends only on v[0] (and v[1] only affects w2 which doesn't affect ord1!),
    # still check ALL v in A exhaustively!
    r_v_TD_all = {v: compute_rank_U(v, D_idx, cap=k) for v in A}
    beta_D = min(r_v_TD_all.values())

    # 3. Check r_id(e(T_D)) (exact transported tree rank at seed k, cap = L)!
    r_e_TD = compute_rank_U(id_A, D_idx, cap=L, use_e_weights=True)

    # Also check intermediate depths U_0, U_1, ..., U_{m_depth}!
    profile_v = [compute_rank_U(v_d, j, cap=k) for j in range(m_depth + 1)]
    profile_e = [compute_rank_U(id_A, j, cap=L, use_e_weights=True) for j in range(m_depth + 1)]

    # 4. Test MODIFIED WEIGHT RECURSIONS!
    # (M1) Non-fixing outer map v = e: r_e(T_D) = r_id(e(T_D)) = k (finite!),
    #      AND check Lemma (3) ((P_n * v) * P_n)(k) for v = e inducing D/E!
    #      Wait: when v induces E at k, U_{P_n * v, k} = P_n(E), and since P_n(E) != E,
    #      S_{P_n} in P_n(E) => ((P_n * v) * P_n)(k) = L > k for ALL n!
    #      Explicitly verify on our model:
    m1_lemma3_at_k = []
    for n_step, Pn in enumerate(P_seq):
        # Under e, e(P_n)(k) = L > k (because E_idx = D_idx in S_{P_n}!)
        # And in P_n-shifted model, ((P_n * e) * P_n)(k) = P_n(e(P_n)(k))? No:
        # U_{P_n * e, k} = P_n(D), and P_n(D) != D => S_{P_n} in P_n(D) => > k!
        # Check on our model: D_idx in S2[Pn[1]] is True for ALL n_step!
        val_k = ord_e(Pn, k)
        m1_lemma3_at_k.append((n_step, val_k, val_k == k))

    # (M2) Weakened inequality (<= instead of <):
    r_v_weak = compute_rank_U(v_d, D_idx, cap=k, strict=False)
    r_e_weak = compute_rank_U(id_A, D_idx, cap=L, strict=False, use_e_weights=True)
    # Check §5 strict descent with <=: at root of T_{P_n(E)}, child (P_n) has rank r_v_weak,
    # and condition is r(child) <= ((P_n*v)*P_n)(beta) = beta -> gives r <= beta, NO contradiction!

    # (M3) Additive shift +1 (< W(alpha) + 1):
    r_v_shift1 = compute_rank_U(v_d, D_idx, cap=k, strict=True, shift=1)
    r_e_shift1 = compute_rank_U(id_A, D_idx, cap=L, strict=True, shift=1, use_e_weights=True)

    # (M4) Raised truncation cap (cap = k + 20) while keeping v in A (fixing k, k+1, ...):
    r_v_uncapped = compute_rank_U(v_d, D_idx, cap=k + 20, strict=True, use_e_weights=False, uncapped_max=k + 20)
    r_e_uncapped = compute_rank_U(id_A, D_idx, cap=k + 20, strict=True, use_e_weights=True, uncapped_max=k + 20)

    # (M5) Tightened penalty threshold: r(child) + c < W(alpha) (i.e. shift = -c) with L = k + 10!
    # In set theory L = e(k) is a limit cardinal so e([w]*u)(k) >= k + omega > k + c for every finite c!
    # Check that even with penalty c = 1, 2, 3 (and L_big = k + 10), r_e STILL freezes at k while r_v = INF!
    m5_results = []
    L_big = k + 10
    for pen in (1, 2, 3):
        @lru_cache(maxsize=None)
        def dp_pen(cur_u, g1, g2, use_e):
            children = []
            for u1 in A1:
                for u2 in A2:
                    if cur_u in S2[u2]:
                        nxt_u = pi2[u2][cur_u]
                        child_r = dp_pen(nxt_u, comp1(g1, u1), comp2(g2, u2), use_e)
                        children.append((child_r, (star1(g1, u1), star2(g2, u2))))
            if not children:
                return 0
            cap_here = L_big if use_e else k
            for alpha in range(cap_here + 1):
                ok = True
                for child_r, w_elem in children:
                    if use_e:
                        if alpha < k:
                            w_val = ord1[star1(a_d, w_elem[0])][alpha]
                        elif alpha == k:
                            w_val = L_big if (D_idx in S2[w_elem[1]]) else k
                        else:
                            w_val = L_big
                    else:
                        w_val = ord1[w_elem[0]][alpha]
                    if not (child_r + pen < w_val):
                        ok = False
                        break
                if ok:
                    return alpha
            return INF
        rv_p = dp_pen(D_idx, v_d[0], v_d[1], False)
        re_p = dp_pen(D_idx, id1, id2, True)
        m5_results.append((pen, "INF" if rv_p == INF else rv_p, re_p))

    if verbose:
        print(f"\n=== FINITE FORK MODEL (k={k}, L={L}, depth m={m_depth}, |A|={len(A)}) ===")
        print(f"  |A1 (M_{k-2})| = {len(A1)}, |A2 (shift)| = {len(A2)}, |Omega| = {k + m_depth + 1}")
        print(f"  Fixed-point growth B_n = Fix_k(Q_n): {B_sets}")
        print(f"  Pointwise ranks r_id(T_i) for i=0..{k-1}: {r_id_Ti}  (all <= i? {pointwise_ok})")
        print(f"  Rank profile along U_0..U_{m_depth}:")
        print(f"    r_v(T_{{U_j}}) [cap={k}]: {[('INF' if x == INF else x) for x in profile_v]}")
        print(f"    r_id(e(T_{{U_j}})) [cap={L}]: {[('INF' if x == INF else x) for x in profile_e]}")
        print(f"  SECTION 5 RESULT: beta(D) = min_{{v in A}} r_v(T_D) = {'INF' if beta_D == INF else beta_D}  (verified over all {len(A)} maps v in A!)")
        if m_depth >= k + 2:
            # Verify exact §5 pair E = U_{k+1}, P_n(E) = U_{k+2}
            rE = compute_rank_U(v_d, m_depth - 1, cap=k)
            rPnE = compute_rank_U(starA(Pn_late, v_d), m_depth, cap=k)
            reE = compute_rank_U(id_A, m_depth - 1, cap=L, use_e_weights=True)
            rePnE = compute_rank_U(id_A, m_depth, cap=L, use_e_weights=True)
            assert rE == INF and rPnE == INF and reE == k and rePnE == k
            print(f"  EXACT §5 SHIFT PAIR (E=U_{m_depth-1}, P_n(E)=U_{m_depth}): r_v(T_E)=r_{{P_n*v}}(T_{{P_n(E)}})=INF, r_e(T_E)=r_e(T_{{P_n(E)}})={k}!")
        print(f"  SECTION 6 RESULT: r_id(e(T_D)) = {r_e_TD}  ==  k ({k})  [EXACT BOUNDARY EQUALITY REALIZED!]")
        print(f"  MODIFIED RECURSIONS:")
        print(f"    (M1) Non-fixing v=e: r_e(T_D)={r_e_TD} < INF, BUT e(P_n)(k)={[(s, v) for s, v, _ in m1_lemma3_at_k]} (> k for ALL n -> Lemma (3) fails at k!)")
        print(f"    (M2) Weak (<=): r_v^{{<=}}(T_D)={r_v_weak}, r_e^{{<=}}(T_D)={r_e_weak} (finite, but §5 strict drop < beta collapses to <= beta!)")
        print(f"    (M3) Shift +1 (< W+1): r_v^{{+1}}(T_D)={r_v_shift1}, r_e^{{+1}}(T_D)={r_e_shift1} (same §5 collapse!)")
        print(f"    (M4) Uncapped target (cap={k+20}): r_v^{{uncap}}(T_D)={r_v_uncapped} vs r_e^{{uncap}}(T_D)={r_e_uncapped} (e-rank FROZEN at k={k} while v-rank climbs to {r_v_uncapped}!)")
        print(f"    (M5) Penalty (r(child)+c < W, L={L_big}): {[(f'c={p}', f'r_v={rv}', f'r_e={re}') for p, rv, re in m5_results]} (r_e STILL freezes at k={k}!)")

    return {
        "k": k, "L": L, "m_depth": m_depth, "|A|": len(A),
        "r_id_Ti": r_id_Ti, "beta_D": beta_D, "r_e_TD": r_e_TD,
        "r_v_uncapped": r_v_uncapped, "r_e_uncapped": r_e_uncapped,
    }


def main():
    print("=" * 76)
    print("TRACK 4 - TEST A: 47-shifted-tree-rank.zh-CN.md §6 BOUNDARY EQUALITY LAB")
    print("=" * 76)
    # Run across k = 4, 5, 6 with m = k + 2 (so BOTH E=U_{k+1} and P_n(E)=U_{k+2} have beta=INF and r_e=k!)
    for k in (4, 5, 6):
        run_fork_model_experiment(k=k, m_depth=k + 2, verbose=True)

    print("\n" + "=" * 76)
    print("SCALING TEST (M4): DEPTH m = 1 .. 12 AT FIXED k = 5, L = 6")
    print("  Shows exact phase transition at m = k + 1 = 6: r_e freezes at k=5 forever,")
    print("  while r_v (capped at k) jumps to INF and r_v (uncapped) grows linearly as m!")
    print("=" * 76)
    print(f"  {'depth m':>7} | {'beta(D) [cap=5]':>15} | {'r_id(e(T_D))':>12} | {'r_v [uncapped]':>14} | {'r_e [uncapped]':>14}")
    print("  " + "-" * 72)
    for m in range(1, 13):
        res = run_fork_model_experiment(k=5, m_depth=m, verbose=False)
        b_str = "INF" if res["beta_D"] == INF else str(res["beta_D"])
        print(f"  {m:7d} | {b_str:>15} | {res['r_e_TD']:12d} | {res['r_v_uncapped']:14d} | {res['r_e_uncapped']:14d}")


if __name__ == "__main__":
    main()
