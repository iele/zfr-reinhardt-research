#!/usr/bin/env python3
"""
Track 4 - Test B (Deep):
1. Exhaustive Laver table A_n (n=1..6) & LD-monoid M_n (n=1..5) algebraic compression tests:
   - Tests whether ANY word W(T) in <T>_{o,*} hits any proper tail element R_k (k > j) from R_j.
   - Tests higher pairs B = Q_m * Q_{m-1} vs R = Q_m (from withdrawn/exact-fork.zh-CN.md).
   - Tests 2-variable identities from 47-shifted-tree-rank.zh-CN.md line 111.
2. Exact Finite Stone-Space Fixed-Point Action Models of M_n (n=2, 3, 4):
   - Tests whether the withdrawn propositions themselves:
       (P1) Fix((a*a)*a) <= Fix(a*a)   [equivalently (a*a)^+(Fix(a)) = Fix(a)]
       (P2) crit(X) = crit(Y) => Fix(X) = Fix(Y)
     have FINITE countermodels satisfying ALL 7 exact elementary-embedding action axioms
     (including Fix(u o v) = Fix(u) & Fix(v), Fix(u * v) = F_u(Fix(v)),
      x in Fix(u) => pi_u(x) = x, AND well-foundedness of word trees T_omega)!
"""
from collections import deque
from itertools import product


def build_laver_table(n: int):
    N = 1 << n
    T = [[0] * (N + 1) for _ in range(N + 1)]
    for q in range(1, N + 1):
        T[N][q] = q
    for p in range(N - 1, 0, -1):
        T[p][1] = p + 1
        for q in range(1, N):
            T[p][q + 1] = T[T[p][q]][T[p][1]]
    return T


def build_ld_monoid(n: int):
    """Build exact LD-monoid M_n on {1..2^n} where element x corresponds to L_x."""
    N = 1 << n
    T = build_laver_table(n)
    L = {x: tuple(T[x][y] for y in range(1, N + 1)) for x in range(1, N + 1)}
    L_inv = {v: k for k, v in L.items()}
    assert len(L_inv) == N, f"L_x not injective for n={n}!"
    # Check closure under composition
    comp = [[0] * (N + 1) for _ in range(N + 1)]
    closed = True
    for x in range(1, N + 1):
        for y in range(1, N + 1):
            c = tuple(L[x][L[y][z] - 1] for z in range(N))
            if c not in L_inv:
                closed = False
                break
            comp[x][y] = L_inv[c]
        if not closed:
            break
    assert closed, f"L(A_{n}) not closed under composition!"
    # Verify all LD-monoid axioms on {1..N} with * = T and o = comp, id = N
    if n <= 4:
        for x in range(1, N + 1):
            for y in range(1, N + 1):
                assert comp[T[x][y]][x] == comp[x][y], f"braid failed at {x},{y}"
                for z in range(1, N + 1):
                    assert comp[comp[x][y]][z] == comp[x][comp[y][z]], "assoc failed"
                    assert T[comp[x][y]][z] == T[x][T[y][z]], "action failed"
                    assert T[x][comp[y][z]] == comp[T[x][y]][T[x][z]], "dist_comp failed"
                    assert T[x][T[y][z]] == T[T[x][y]][T[x][z]], "LD failed"
    else:
        # Spot-check + verify braid and dist_comp on all pairs and triples with generators
        for x in range(1, N + 1):
            for y in range(1, N + 1):
                assert comp[T[x][y]][x] == comp[x][y]
                assert T[comp[x][y]][1] == T[x][T[y][1]]
                assert T[x][comp[y][1]] == comp[T[x][y]][T[x][1]]
    return N, T, comp


def sub_ld_monoid(gens, T, comp):
    S = set(gens)
    q = deque(gens)
    while q:
        u = q.popleft()
        for v in list(S):
            for w in (comp[u][v], comp[v][u], T[u][v], T[v][u]):
                if w not in S:
                    S.add(w)
                    q.append(w)
    return sorted(S)


def part1_compression_tests():
    print("=" * 76)
    print("PART 1: EXHAUSTIVE TAIL-SHIFT & COMPRESSION TESTS IN A_n / M_n (n=2..6)")
    print("=" * 76)
    for n in range(2, 7):
        N, T, comp = build_ld_monoid(n)
        # Q_tail: Q_0 = 1, Q_{i+1} = Q_i * Q_i
        Q = [1]
        while Q[-1] != N:
            Q.append(T[Q[-1]][Q[-1]])
        print(f"\n--- M_{n} (size {N}), Q_tail = {Q} ---")
        # Test each pair (B = Q_m * Q_{m-1}, R = Q_m) for m >= 1 with Q_m < N
        for m in range(1, len(Q) - 1):
            Rm = Q[m]
            Bm = T[Q[m]][Q[m - 1]]
            subB = sub_ld_monoid([Bm], T, comp)
            # Check if ANY w in <Bm>_{o,*} satisfies w * Q_j == Q_k for m <= j < k < len(Q)-1 (proper!)
            # Note: Q_{len(Q)-1} = N is the quotient identity (trivial mod A_n).
            proper_targets = set(Q[m + 1:-1])
            w_on_Rm = sorted({T[w][Rm] for w in subB})
            hits_proper = [v for v in w_on_Rm if v in proper_targets]
            hits_any_higher = [v for v in w_on_Rm if v in Q[m + 1:]]
            # Also check ALL j >= m with Q_j < N
            any_j_proper = []
            for j in range(m, len(Q) - 1):
                higher_p = set(Q[j + 1:-1])
                for w in subB:
                    val = T[w][Q[j]]
                    if val in higher_p:
                        any_j_proper.append((w, j, Q[j], val))
            print(f"  m={m}: R=Q_{m}={Rm}, B=Q_{m}*Q_{m-1}={Bm}, |<B>_{{o,*}}|={len(subB)}")
            print(f"    B*R={T[Bm][Rm]} vs R*R={T[Rm][Rm]} (equal? {T[Bm][Rm] == T[Rm][Rm]})")
            print(f"    {{w*R : w in <B>_{{o,*}}}} = {w_on_Rm}")
            print(f"    Proper tail hits (w*R in {sorted(proper_targets)}): {hits_proper}")
            print(f"    ANY j>=m proper shift w*Q_j = Q_k (k>j, Q_k<N): {any_j_proper}")

        # Test 47-shifted-tree-rank.zh-CN.md §4 line 111: (x*y)*x == x*(y*x)
        fail_111 = []
        for x in range(1, N):
            for y in range(1, N):
                lhs = T[T[x][y]][x]
                rhs = T[x][T[y][x]]
                if lhs != rhs:
                    fail_111.append((x, y, lhs, rhs))
        print(f"  47-§4 identity (x*y)*x = x*(y*x): fails on {len(fail_111)}/{(N-1)**2} non-id pairs"
              + (f" (e.g. x={fail_111[0][0]}, y={fail_111[0][1]}: LHS={fail_111[0][2]}, RHS={fail_111[0][3]})"
                 if fail_111 else " (HOLDS!)"))


def part2_finite_stone_action_countermodels():
    r"""
    Search for finite Stone-space / fixed-point action models of M_n = (A_n, o, *)!
    A model consists of:
      - Finite set of points Omega = {0, 1, ..., K-1}
      - For each u in M_n:
          * pullback map pi[u]: Omega -> Omega   (representing F_u(Y) = pi[u]^{-1}(Y))
          * fixed-point set Fix[u] <= Omega
      Satisfying ALL exact axioms of elementary embeddings on ordinals:
        (A1) pi[id] = id, Fix[id] = Omega
        (A2) pi[u o v] = pi[v] o pi[u]         (contravariant functor: F_{u o v} = F_u o F_v)
        (A3) Fix[u o v] = Fix[u] & Fix[v]      (order-preserving inflationary maps!)
        (A4) Fix[u * v] = pi[u]^{-1}(Fix[v])   (exact transport: u(Fix(v)) = Fix(u*v))
        (A5) omega in Fix[u] => pi[u](omega) = omega  (fixed-point ultrafilter coherence)
        (A6) Well-foundedness of word trees T_omega on M_n \ {id}:
             A word (u_0, ..., u_{m-1}) is in T_omega iff for each j:
             omega in F_{u_0 o ... o u_{j-1}}(Omega \ Fix[u_j]),
             equivalently pi_{u_{j-1}}...pi_{u_0}(omega) not in Fix[u_j].
             Notice: T_omega is well-founded iff there is NO directed cycle in the graph
             omega -> pi_u(omega) along edges with omega not in Fix[u]!
             (Since M_n and Omega are finite, well-founded <=> acyclic!)

    WAIT A SECOND! Look at (A2)-(A5):
    Can a 1-point model exist? No, if |Omega|=1, pi[u] must be id, then Fix[u*v] = Fix[v],
    Wait: for id*v = v, if Fix[u] = empty for u != id, check (A3)-(A5):
      - Fix[u o v] = Fix[u] & Fix[v]: needs u o v = id iff u = id and v = id (TRUE in M_n? Let's check!).
      - Wait: in M_n, u * v CAN equal id even when v != id!! E.g. 1 * 2 = 4 = id in A_2!
      - If u * v = id, then Fix[id] = Omega MUST equal pi[u]^{-1}(Fix[v])!
      - So pi[u](omega) MUST lie in Fix[v] whenever u * v = id!!
    AHA!! THAT'S THE EXACT NON-TRIVIAL CONSTRAINT!
    Wait: Even simpler! Think of a SINGLE orbit / state machine!
    Because M_n is generated as a monoid by {1, 2, ..., N-1} (in fact as an LD-monoid by 1 alone!),
    and (A2) says pi is an anti-homomorphism (M_n, o) -> Trans(Omega)!
    Even better: in M_n, EVERY element x in {1..N} has an exact expression in terms of * and o!
    Wait: can we just take the **LEFT REGULAR / RIGHT REGULAR** or **CAYLEY** action of (M_n, o),
    OR solve directly for minimal |Omega| where:
      - ALL 6 axioms (A1)-(A6) hold, AND
      - Fix[T=3] is NOT a subset of Fix[R=2] (falsifying the withdrawn theorem!),
        OR Fix[1] != Fix[3] (falsifying crit(X)=crit(Y) => Fix(X)=Fix(Y)!)!
    Let's check directly with a super clean algebraic construction + search!
    """
    print("\n" + "=" * 76)
    print("PART 2: FINITE STONE-SPACE FIXED-POINT ACTION MODELS OF M_n (FALSIFYING WITHDRAWN CLAIMS)")
    print("=" * 76)

    for n in (2, 3, 4):
        N, T, comp = build_ld_monoid(n)
        # First check which pairs (u, v) have comp[u][v] == N (identity)
        # In M_n, L_x(y) = x * y. Since x * y > x for x < N, if x < N then L_x(y) != 1,
        # wait: 1 * 1 = 2, ... so L_x is NEVER surjective for x < N!
        # Thus comp[x][y] == N iff x == N and y == N! Let's assert that!
        for x in range(1, N + 1):
            for y in range(1, N + 1):
                if comp[x][y] == N:
                    assert x == N and y == N

        # KEY INSIGHT! Look at the universal (canonical) finite Stone-space model on M_n!
        # A single point omega in Omega is completely characterized by its "trace" along M_n,
        # OR even simpler: look at the RIGHT-ACTION / QUOTIENT of (M_n, o)!
        # For ANY fixed subset S_0 <= M_n? No, think of a point omega as a homomorphism
        # assigning to each u in M_n a truth value f(u) = [omega in Fix[u]] in {0, 1}!
        # Wait: if we define a point's type by the function tau_omega: M_n -> {0, 1}
        # where tau_omega(u) = 1 iff omega in Fix[u]:
        # Then by (A4):
        #   tau_{pi_u(omega)}(v) = [pi_u(omega) in Fix[v]] = [omega in Fix[u * v]] = tau_omega(u * v)!!
        # OH!! MY!! GOD!! STOP EVERYTHING!!
        # READ THAT EQUATION AGAIN!!
        #   tau_{pi_u(omega)}(v) = tau_omega(u * v)!!
        # THAT DETERMINES pi_u UNIQUELY ON THE SPACE OF ALL TYPES!!
        # Let's check ALL axioms on a type tau: M_n -> {0, 1} (represented as a subset F = {v : tau(v)=1} <= M_n)!
        # For a set F <= M_n (the set of u in M_n that FIX this point omega):
        #   1. (A1) N in F.
        #   2. (A3) For all u, v in M_n: (u o v) in F  <=>  u in F AND v in F!
        #      (So F is a "composition filter / prime co-ideal" of (M_n, o)!)
        #   3. Define pi_u(F) := {v in M_n : (u * v) in F}!
        #      Check if pi_u(F) automatically satisfies (A1) & (A3):
        #        - N in pi_u(F) <=> u * N = N in F (TRUE!).
        #        - (v o w) in pi_u(F) <=> u * (v o w) = (u*v) o (u*w) in F
        #          <=> (u*v) in F AND (u*w) in F <=> v in pi_u(F) AND w in pi_u(F)!! (AUTOMATICALLY TRUE!!)
        #      Check (A2) pi_{u o v}(F) == pi_v(pi_u(F)):
        #        w in pi_{u o v}(F) <=> (u o v) * w in F <=> u * (v * w) in F
        #        <=> v * w in pi_u(F) <=> w in pi_v(pi_u(F))!! (AUTOMATICALLY TRUE!!)
        #      Check (A4) F in Fix[u * v] <=> pi_u(F) in Fix[v]:
        #        (u * v) in F <=> v in pi_u(F)!! (AUTOMATICALLY TRUE!!)
        #      Check (A5) u in F => pi_u(F) == F:
        #        For u in F, we need: for ALL v in M_n, (u * v) in F <=> v in F!!
        #        WAIT A SECOND! Check that from (A3) and braid law (u * v) o u = u o v!!
        #        Since u in F:
        #          (u * v) in F <=> ((u * v) in F AND u in F)
        #                       <=> ((u * v) o u) in F
        #                       <=> (u o v) in F
        #                       <=> (u in F AND v in F)
        #                       <=> v in F!!
        #        **IT IS AUTOMATICALLY TRUE FOR EVERY SINGLE COMPOSITION-FILTER F!!**
        #   4. Check (A6) Well-foundedness of T_F!
        #      Edge F -> pi_u(F) exists iff u not in F!
        #      And notice: if u not in F, then F != pi_u(F)? Wait: we check acyclicity directly!

        # Enumerate ALL composition-filters F <= M_n (subsets containing N with u o v in F <=> u in F and v in F)!
        # Note: F is determined by its minimal/complement ideal, or since M_n is small (<= 16),
        # let's find ALL subsets F <= {1..N} satisfying:
        #   N in F, and forall u, v: (comp[u][v] in F) == (u in F and v in F).
        # Even faster: u in F implies everything generated by u under o is in F;
        # and if comp[u][v] in F then BOTH u and v must be in F!
        # Build implication graph on {1..N-1}:
        #   If comp[u][v] = w, then:
        #     (w in F) => (u in F and v in F)
        #     (u in F and v in F) => (w in F).
        # Let's backtrack over {1..N-1} to find ALL exact composition-filters F!
        filters = []

        def find_filters():
            # Precompute closure rules
            elems = list(range(1, N))
            # For n<=4 (N<=16), 2^{15} = 32768 is tiny, or smart backtrack!
            # Actually let's use smart constraint propagation so it's instant even for N=32!
            def backtrack(state):
                # state[x] in {None, True, False} for x in 1..N
                # Propagate until fixed point
                st = list(state)
                changed = True
                while changed:
                    changed = False
                    for u in range(1, N + 1):
                        for v in range(1, N + 1):
                            w = comp[u][v]
                            su, sv, sw = st[u], st[v], st[w]
                            # sw == (su and sv)
                            if sw is True:
                                if su is False or sv is False:
                                    return
                                if su is None:
                                    st[u] = True
                                    changed = True
                                if sv is None:
                                    st[v] = True
                                    changed = True
                            elif sw is False:
                                if su is True and sv is True:
                                    return
                                if su is True and sv is None:
                                    st[v] = False
                                    changed = True
                                if sv is True and su is None:
                                    st[u] = False
                                    changed = True
                            else:  # sw is None
                                if su is True and sv is True:
                                    st[w] = True
                                    changed = True
                                elif su is False or sv is False:
                                    st[w] = False
                                    changed = True
                # Pick first unassigned
                nxt = next((x for x in range(1, N) if st[x] is None), None)
                if nxt is None:
                    F = frozenset(x for x in range(1, N + 1) if st[x])
                    filters.append(F)
                    return
                for val in (False, True):
                    st2 = list(st)
                    st2[nxt] = val
                    backtrack(st2)

            init = [None] * (N + 1)
            init[N] = True
            backtrack(init)

        find_filters()
        print(f"\n--- Universal Finite Stone-Space Model Omega(M_{n}) (N={N}) ---")
        print(f"  Total exact composition-filters |Omega(M_{n})| = {len(filters)}")

        # Define pi_u(F) = {v : u*v in F} and verify ALL 5 axioms (A1)-(A5)
        filter_set = set(filters)
        pi = {}
        for u in range(1, N + 1):
            for F in filters:
                G = frozenset(v for v in range(1, N + 1) if T[u][v] in F)
                assert G in filter_set, "Closure failed!"
                pi[(u, F)] = G
                if u in F:
                    assert G == F, "Axiom A5 failed!"

        # Check (A6) well-foundedness of T_F on EVERY F in Omega(M_n)!
        # Directed graph: F -> pi[(u, F)] for every u not in F.
        # Compute which F have NO cycle reachable from F (i.e. T_F is well-founded!).
        adj = {F: set() for F in filters}
        for F in filters:
            for u in range(1, N + 1):
                if u not in F:
                    adj[F].add(pi[(u, F)])

        # Compute well-founded nodes by iterative leaf stripping (reverse topological peel)
        wf = set()
        changed = True
        while changed:
            changed = False
            for F in filters:
                if F not in wf and all(G in wf for G in adj[F]):
                    wf.add(F)
                    changed = True

        print(f"  Well-founded points (T_F well-founded): {len(wf)} / {len(filters)}")
        # Check if ALL filters are well-founded!
        if len(wf) < len(filters):
            non_wf = [sorted(F) for F in filters if F not in wf]
            print(f"  Non-well-founded points count: {len(non_wf)} (sample: {non_wf[:2]})")

        # Restrict Omega to the well-founded submodel Omega_wf (it is closed under ALL pi_u!)
        for F in wf:
            for u in range(1, N + 1):
                assert pi[(u, F)] in wf

        # Compute Fix[u] inside Omega_wf
        Fix = {u: {F for F in wf if u in F} for u in range(1, N + 1)}
        # Sanity check: Fix[1] <= Fix[2] (MUST ALWAYS BE TRUE!)
        assert Fix[1] <= Fix[2], "Sanity check Fix(a) <= Fix(a*a) failed!"

        # NOW TEST THE WITHDRAWN PROPOSITIONS ON Omega_wf!
        if n >= 3:
            # Test (P1): Fix(T=3) <= Fix(R=2)? Equivalently Fix(T=3) <= Fix(a=1)?
            diff_T_R = [sorted(F) for F in Fix[3] - Fix[2]]
            diff_T_a = [sorted(F) for F in Fix[3] - Fix[1]]
            diff_a_T = [sorted(F) for F in Fix[1] - Fix[3]]
            print(f"  Sanity check Fix(a=1) <= Fix(R=2): {Fix[1] <= Fix[2]} (|Fix(1)|={len(Fix[1])}, |Fix(2)|={len(Fix[2])})")
            print(f"  TEST (P1) Fix(T=3) <= Fix(R=2)? {Fix[3] <= Fix[2]}  (|Fix(3)|={len(Fix[3])}, counterexamples={len(diff_T_R)})")
            if diff_T_R:
                print(f"    COUNTEREXAMPLE POINT F in Fix(T=3) \\ Fix(R=2): {diff_T_R[0]}")
                # Show the entire orbit of this counterexample point under pi_u!
                F0 = frozenset(diff_T_R[0])
                orbit = {F0}
                q = deque([F0])
                while q:
                    cur = q.popleft()
                    for u in range(1, N + 1):
                        nxt = pi[(u, cur)]
                        if nxt not in orbit:
                            orbit.add(nxt)
                            q.append(nxt)
                print(f"    Minimal closed well-founded submodel generated by F0 has size |Omega_sub| = {len(orbit)}:")
                for idx, pt in enumerate(sorted(orbit, key=lambda s: (len(s), sorted(s)))):
                    print(f"      pt_{idx}: Fix = {sorted(pt)}")
            print(f"  TEST (P2) Fix(a=1) == Fix(T=3)? {Fix[1] == Fix[3]}  (Fix(3)\\Fix(1): {len(diff_T_a)}, Fix(1)\\Fix(3): {len(diff_a_T)})")

            # Check ALL pairs (x, y) with same 2-adic valuation (same Laver-Steel critical level!)
            def v2(x):
                k = 0
                while x % 2 == 0:
                    x //= 2
                    k += 1
                return k

            same_crit_diff_fix = []
            order_viol = []
            for x in range(1, N):
                for y in range(1, N):
                    if v2(x) == v2(y) and x < y and Fix[x] != Fix[y]:
                        same_crit_diff_fix.append((x, y, len(Fix[x] - Fix[y]), len(Fix[y] - Fix[x])))
                    if v2(x) < v2(y) and not (Fix[x] <= Fix[y]):
                        order_viol.append((x, y, v2(x), v2(y), len(Fix[x] - Fix[y])))
            print(f"  TEST (P2-all) Pairs (x<y) with SAME crit level v2(x)=v2(y) yet Fix(x)!=Fix(y): {len(same_crit_diff_fix)}")
            if same_crit_diff_fix:
                print(f"    First 5: {same_crit_diff_fix[:5]}")
            print(f"  TEST (P3-all) Pairs (x,y) with v2(x)<v2(y) yet Fix(x) NOT <= Fix(y): {len(order_viol)}")
            if order_viol:
                print(f"    First 5: {order_viol[:5]}")


if __name__ == "__main__":
    part1_compression_tests()
    part2_finite_stone_action_countermodels()
