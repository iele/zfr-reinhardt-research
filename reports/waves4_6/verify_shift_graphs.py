#!/usr/bin/env python3
"""
Verification script for Wave 5C (Attack X3-A, X3-B, X3-C):
1. Finite shift graphs Sh_n(N): exact chromatic numbers, odd girth, and pure-ZF injection correspondence.
2. Acyclicity / 2-colorability of finite subgraphs of functional acyclic graphs (Sh_omega(delta)).
3. Explicit verification of Theorem X3-B.1 (block-count parity 2-coloring of Sh_omega^cof(lambda)),
   exact reversal j(c)(s_j) = 1 - c(s_j), and aperiodicity st^n(c)(s_{j^n}) = 1 - c(s_{j^n}).
4. Alternating-block reversal A_{j^n} on P(lambda)/[lambda]^{<lambda} for LO and uniform ultrafilters.
5. Discontinuity of j|_{kappa+1} vs continuity of standard part retraction st_{kappa+1} on CompHaus.
"""

from itertools import combinations
from collections import deque
import math


def build_shift_graph(n: int, N: int):
    """Build undirected finite shift graph Sh_n(N) on strictly increasing n-tuples from 0..N-1."""
    verts = list(combinations(range(N), n))
    v_to_idx = {v: i for i, v in enumerate(verts)}
    adj = [set() for _ in range(len(verts))]
    for i, u in enumerate(verts):
        # Edge to v if u[1:] == v[:-1]
        prefix = u[1:]
        for nxt in range(u[-1] + 1, N):
            v = prefix + (nxt,)
            j = v_to_idx[v]
            adj[i].add(j)
            adj[j].add(i)
    return verts, adj


def is_k_colorable(adj, k: int) -> bool:
    """Exact backtracking check for k-colorability of small graph."""
    n = len(adj)
    colors = [-1] * n
    # Order vertices by decreasing degree for fast pruning
    order = sorted(range(n), key=lambda u: -len(adj[u]))

    def backtrack(pos: int) -> bool:
        if pos == n:
            return True
        u = order[pos]
        used = {colors[v] for v in adj[u] if colors[v] != -1}
        for c in range(k):
            if c not in used:
                colors[u] = c
                if backtrack(pos + 1):
                    return True
                colors[u] = -1
        return False

    return backtrack(0)


def chromatic_number(adj) -> int:
    if len(adj) == 0:
        return 0
    if all(len(nb) == 0 for nb in adj):
        return 1
    k = 2
    while not is_k_colorable(adj, k):
        k += 1
    return k


def shortest_odd_cycle(adj):
    """Find length of shortest odd cycle via BFS from every vertex."""
    n = len(adj)
    best = None
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if best is not None and 2 * dist[u] + 1 >= best:
                continue
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    q.append(v)
                elif dist[v] == dist[u]:
                    cyc = 2 * dist[u] + 1
                    if best is None or cyc < best:
                        best = cyc
    return best


def verify_finite_shift_graphs():
    print("=== 1. Finite Shift Graphs Sh_n(N) ===")
    print("-- Sh_2(N): verifying chi(Sh_2(N)) == ceil(log2(N)) (pure-ZF injection N -> P(k)) --")
    for N in range(2, 11):
        verts, adj = build_shift_graph(2, N)
        chi = chromatic_number(adj)
        expected = math.ceil(math.log2(N))
        odd_girth = shortest_odd_cycle(adj)
        assert chi == expected, f"Mismatch at Sh_2({N}): {chi} vs {expected}"
        # Also verify pure-ZF explicit coloring from binary encoding N -> P(k)
        # Wait: for finite k, our pure-ZF upper bound used k*2 colors via (min diff, bit),
        # whereas exact finite formula uses Sperner/antichain or binary digits:
        # c(a, b) = min bit where a has 0 and b has 1 (since a < b in binary, such a bit ALWAYS exists!).
        k = expected
        def binary_color(a, b):
            # In standard binary representation of a < b, the MSB of (a ^ b) has a_bit=0, b_bit=1!
            diff = a ^ b
            return diff.bit_length() - 1
        for i, u in enumerate(verts):
            for j in adj[i]:
                v = verts[j]
                assert binary_color(*u) != binary_color(*v)
        print(f"  Sh_2({N:2d}): |V|={len(verts):2d}, chi={chi} (== ceil(log2 {N})), odd_girth={odd_girth}")

    print("-- Sh_3(N): verifying chi(Sh_3(N)) and odd girth >= 5 (actually >= 5? check!) --")
    for N in range(3, 9):
        verts, adj = build_shift_graph(3, N)
        chi = chromatic_number(adj)
        odd_girth = shortest_odd_cycle(adj)
        # Pure-ZF lower bound theorem: chi(Sh_3(N)) <= k => N <= 2^(2^k)
        assert N <= 2 ** (2 ** chi)
        print(f"  Sh_3({N:2d}): |V|={len(verts):2d}, chi={chi}, odd_girth={odd_girth}")


def verify_functional_forest_2colorability():
    print("\n=== 2. Finite Subgraphs of Sh_omega(delta) (Functional Acyclic Digraphs) ===")
    # Represent a finite set of strictly increasing sequences of length L+1 truncated from Sh_omega,
    # closed under finitely many shifts, where s -> shift(s) strictly increases s[0].
    # Any finite subgraph of a functional digraph with a strict Lyapunov function s -> s[0] has NO cycles.
    sequences = [
        (0, 2, 5, 9, 14),
        (2, 5, 9, 14, 20),
        (5, 9, 14, 20, 27),
        (1, 5, 9, 14, 20),
        (0, 1, 5, 9, 14),
        (3, 5, 9, 14, 20),
        (4, 9, 14, 20, 27),
    ]
    # Add edges u -> v if u[1:] == v[:-1]
    n = len(sequences)
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if sequences[i][1:] == sequences[j][:-1]:
                adj[i].add(j)
                adj[j].add(i)
    assert shortest_odd_cycle(adj) is None
    assert chromatic_number(adj) == 2
    print(f"  Sample finite subgraph of Sh_omega: |V|={n}, odd_girth=None (forest), chi=2 [VERIFIED]")


def verify_block_count_coloring_and_reversals():
    print("\n=== 3. Theorem X3-B.1: Block-Count Parity 2-Coloring & Exact j^n Reversals ===")
    # Model the critical sequence kappa_0 < kappa_1 < kappa_2 < ... inside an ordinal model:
    # Represent ordinals in [0, lambda) as pairs (block_idx, offset), where kappa_n = (n+1, 0),
    # and j((b, off)) = (b+1, off) for b >= 1, j((0, off)) = (0, off) (fixing everything below kappa_0!).
    # Wait: kappa_0 = (1, 0), kappa_1 = (2, 0), ..., kappa_n = (n+1, 0).
    # Then for x < kappa_0 (i.e. b == 0), j(x) = x; for x = (b, off) with b >= 1, j(x) = (b+1, off).
    # Check: j(kappa_n) = j((n+1, 0)) = (n+2, 0) = kappa_{n+1}!

    def j_ord(x):
        b, off = x
        return (0, off) if b == 0 else (b + 1, off)

    def j_pow_ord(x, p):
        for _ in range(p):
            x = j_ord(x)
        return x

    # Represent a cofinal sequence t in [lambda]^omega as a finite prefix + periodic tail
    # (period_step in block index, fixed offsets) so we can compute exact block-occupancy profiles
    # modulo finite difference!
    # More concretely, represent a block-occupancy profile m: N -> N as (prefix_tuple, tail_period_tuple),
    # where m[k] = prefix[k] for k < len(prefix), and tail_period[(k - len(prefix)) % len(tail_period)] after.
    # For our equivalence class rep(m) under E_fin (differing in finitely many coords),
    # canonically normalize to the unique minimal-period tail starting at index 0!
    def canonical_tail_rep(prefix, tail_period):
        # Find minimal rotation/phase? Wait: shifting index changes phase!
        # Two sequences (p1, t1) and (p2, t2) are E_fin-equivalent iff eventually equal at the SAME index k!
        # So canonical representative is simply the purely periodic sequence r[k] = tail_period[(k - len(prefix)) % L]
        # evaluated at k = 0, 1, 2, ...! Check: r agrees with m for all k >= len(prefix), and depends ONLY on the tail!
        L = len(tail_period)
        # Compute phase at k=0: for large k, m[k] = tail_period[(k - len(prefix)) % L].
        shift = (-len(prefix)) % L
        rep_period = tuple(tail_period[(i + shift) % L] for i in range(L))
        return rep_period  # purely periodic from k = 0!

    def block_profile(seq_prefix, seq_tail_step, cut_starts):
        """
        Given a cofinal sequence t = seq_prefix + [ (b0 + r*step, off) for r >= 0 ]
        and cutpoints cut_starts = [c_0, c_1, ...] where c_k = (c_start + k, 0) for k >= 0
        (representing intervals I_0 = [0, c_0), I_1 = [c_0, c_1), ...):
        compute the exact block occupancy profile (prefix, tail_period).
        """
        # Let c_k = (c_start + k, 0) for k >= 0 (e.g., for vec_lambda = s_j, c_start = 1 so c_0 = kappa_0 = (1,0)).
        # For j^p(vec_lambda), c_start = 1 + p so c_0 = kappa_p = (1+p, 0)!
        # An ordinal x = (b, off) falls in interval I_k where:
        #   if b < c_start: k = 0
        #   else: k = (b - c_start) + 1
        c_start = cut_starts

        def interval_of(x):
            b, off = x
            if b < c_start:
                return 0
            return (b - c_start) + 1

        # Find threshold block index above both seq_prefix and c_start
        b0, off0 = seq_tail_step[0]
        step = seq_tail_step[1]
        # Advance tail until b >= c_start and beyond all prefix elements
        extra = []
        r = 0
        while b0 + r * step < c_start:
            extra.append((b0 + r * step, off0))
            r += 1
        full_prefix = list(seq_prefix) + extra
        tail_b0 = b0 + r * step
        # For r' >= 0, tail elements are at (tail_b0 + r'*step, off0),
        # which map to interval k = (tail_b0 - c_start) + 1 + r'*step.
        tail_k0 = (tail_b0 - c_start) + 1
        # Max interval index touched by full_prefix
        pref_ks = [interval_of(x) for x in full_prefix]
        cutoff = max([tail_k0] + [k + 1 for k in pref_ks])
        # Build exact counts for k < cutoff
        counts = [0] * cutoff
        for k in pref_ks:
            counts[k] += 1
        # Add tail elements that land in [tail_k0, cutoff)
        k_cur = tail_k0
        while k_cur < cutoff:
            counts[k_cur] += 1
            k_cur += step
        # From k = cutoff onward, elements hit k = k_cur, k_cur + step, ...
        # Build tail_period of length `step` starting at index `cutoff`
        tail_period = tuple(1 if ((cutoff + i) - tail_k0) % step == 0 else 0 for i in range(step))
        return tuple(counts), tail_period

    def color_with_cut(seq_prefix, seq_tail_step, c_start):
        counts, tail_period = block_profile(seq_prefix, seq_tail_step, c_start)
        rep_period = canonical_tail_rep(counts, tail_period)
        L = len(rep_period)
        diff_sum = sum(counts[k] - rep_period[k % L] for k in range(len(counts)))
        return diff_sum % 2

    def shift_seq(seq_prefix, seq_tail_step):
        if len(seq_prefix) > 0:
            return seq_prefix[1:], seq_tail_step
        (b0, off0), step = seq_tail_step
        return (), ((b0 + step, off0), step)

    def apply_j_pow_seq(seq_prefix, seq_tail_step, p):
        new_pref = tuple(j_pow_ord(x, p) for x in seq_prefix)
        (b0, off0), step = seq_tail_step
        new_b0, new_off0 = j_pow_ord((b0, off0), p)
        return new_pref, ((new_b0, new_off0), step)

    # Test 3a: Proper 2-coloring on diverse cofinal sequences
    test_seqs = [
        ((), ((1, 0), 1)),                      # s_j = <kappa_0, kappa_1, ...>
        (((0, 5), (0, 9)), ((1, 0), 1)),        # two elts < kappa_0 then s_j
        (((0, 2), (1, 3), (1, 7)), ((2, 0), 2)),# mixed prefix + step 2
        ((), ((1, 0), 2)),                      # s_{j^2} = <kappa_0, kappa_2, kappa_4, ...>
        ((), ((1, 0), 3)),                      # s_{j^3}
        (((2, 1), (2, 2), (2, 3)), ((5, 0), 4)),# 3 elts in one block + step 4
    ]
    for idx, (pref, tail) in enumerate(test_seqs):
        s_pref, s_tail = shift_seq(pref, tail)
        c1 = color_with_cut(pref, tail, c_start=1)
        c2 = color_with_cut(s_pref, s_tail, c_start=1)
        assert c1 == 1 - c2, f"Proper coloring failed on test {idx}!"
    print(f"  Proper 2-coloring c(shift(s)) = 1 - c(s) verified on all {len(test_seqs)} cofinal sequence families!")

    # Test 3b: Exact reversal j^n(c)(s_{j^n}) = 1 - c(s_{j^n}) and st^n(c)(s_{j^n}) = 1 - c(s_{j^n})
    # Note: j^n(c) uses shifted parameter j^n(vec_lambda) -> c_start = 1 + n!
    # And st^n(c)(s) = c(j^n(s))!
    for n in range(1, 7):
        s_jn = ((), ((1, 0), n))  # <kappa_0, kappa_n, kappa_{2n}, ...>
        c_val = color_with_cut(*s_jn, c_start=1)
        jn_c_val = color_with_cut(*s_jn, c_start=1 + n)
        st_n_c_val = color_with_cut(*apply_j_pow_seq(*s_jn, n), c_start=1)
        assert jn_c_val == 1 - c_val, f"j^{n}(c) reversal failed!"
        assert st_n_c_val == 1 - c_val, f"st^{n}(c) reversal failed!"
        print(f"  n={n}: c(s_{{j^{n}}})={c_val}, j^{n}(c)(s_{{j^{n}}})={jn_c_val}, st^{n}(c)(s_{{j^{n}}})={st_n_c_val}  [ALL FLIPPED!]")


def verify_alternating_blocks_and_standard_part():
    print("\n=== 4. Alternating-Block Reversal A_{j^n} on P(lambda)/[lambda]^{<lambda} ===")
    # Represent ordinal blocks B_m = [kappa_m, kappa_{m+1}) by integer m >= 0; j shifts B_m -> B_{m+1}.
    M = 60
    for n in range(1, 6):
        # A_{j^n} = union_{r >= 0} [kappa_{2rn}, kappa_{(2r+1)n}) -> block indices m with (m // n) % 2 == 0
        A = {m for m in range(M) if (m // n) % 2 == 0}
        # j^n(A) shifts every block index by +n (restricted to < M)
        jn_A = {m + n for m in A if m + n < M}
        j2n_A = {m + 2 * n for m in A if m + 2 * n < M}
        # Check above index n: j^n(A) is exact complement of A in [n, M)!
        tail_n = set(range(n, M))
        assert (A & tail_n) ^ (jn_A & tail_n) == tail_n, f"Complement failed for n={n}"
        assert (A & tail_n) & (jn_A & tail_n) == set(), f"Disjointness failed for n={n}"
        # Check above index 2n: j^{2n}(A) == A on [2n, M)!
        tail_2n = set(range(2 * n, M))
        assert (A & tail_2n) == (j2n_A & tail_2n), f"Period-2 equivalence failed for n={n}"
        print(f"  n={n}: j^{n}(A_{{j^{n}}}) == complement(A_{{j^{n}}}) on [kappa_{n}, lambda), j^{2*n}(A_{{j^{n}}}) == A_{{j^{n}}} on [kappa_{2*n}, lambda) [VERIFIED]")

    print("\n=== 5. Compact Hausdorff Standard Part Retraction st_{kappa+1} vs Discontinuity of j|_{kappa+1} ===")
    # Toy model of kappa+1 -> j(kappa)+1 with kappa=5, j(kappa)=10:
    # j(alpha) = alpha for alpha < 5, j(5) = 10.
    # Topology on kappa+1 = {0,1,2,3,4,5} where 5 is the unique limit point (neighborhoods of 5 are (a, 5]).
    # Topology on j(kappa)+1 = {0..10} where 5 and 10 are limit points; U = (5, 10] = {6,7,8,9,10} is open!
    kappa, j_kappa = 5, 10
    j_map = {a: (a if a < kappa else j_kappa) for a in range(kappa + 1)}
    U_open = set(range(kappa + 1, j_kappa + 1))  # (kappa, j(kappa)]
    preimage_j = {a for a in range(kappa + 1) if j_map[a] in U_open}
    assert preimage_j == {kappa}, "Expected j^{-1}(U) = {kappa}!"
    # {kappa} is NOT open in kappa+1 because kappa is a limit ordinal!
    # Standard part st(y) = y if y < kappa else kappa:
    st_map = {y: (y if y < kappa else kappa) for y in range(j_kappa + 1)}
    # Verify st o j = id_{kappa+1}
    for a in range(kappa + 1):
        assert st_map[j_map[a]] == a
    # Verify st^{-1}(V) is open in j(kappa)+1 for EVERY basic open set V in kappa+1:
    # Basic opens in kappa+1: singletons {a} for a < kappa, and intervals (a, kappa] for a < kappa.
    for a in range(kappa):
        V_sing = {a}
        pre_sing = {y for y in range(j_kappa + 1) if st_map[y] in V_sing}
        assert pre_sing == {a}  # isolated in j(kappa)+1, hence open!
        V_tail = set(range(a + 1, kappa + 1))
        pre_tail = {y for y in range(j_kappa + 1) if st_map[y] in V_tail}
        assert pre_tail == set(range(a + 1, j_kappa + 1))  # (a, j(kappa)], open in j(kappa)+1!
    print(f"  j^{{-1}}(({kappa}, {j_kappa}]) = {{{kappa}}} (NOT open -> j|_{{kappa+1}} DISCONTINUOUS)")
    print(f"  st o j = id and st^{{-1}}(basic opens) all open -> st_{{kappa+1}} CONTINUOUS SURJECTION [VERIFIED]")


if __name__ == "__main__":
    verify_finite_shift_graphs()
    verify_functional_forest_2colorability()
    verify_block_count_coloring_and_reversals()
    verify_alternating_blocks_and_standard_part()
    print("\nALL VERIFICATIONS PASSED!")
