"""
Sanity-check script for Track 1 counterexamples:
1. Weighted tree absorbing-ceiling counterexample (47 §6).
2. Exact recursion check for shifted / modified recursions (1).
3. Strict-bound dichotomy check on successor vs limit-like trees.
"""

def compute_weighted_rank(tree, weight_fn, cap=None, strict=True, shift_rhs=0):
    """
    tree: dict node -> list of (edge_label, child_node)
    weight_fn(node, edge_label, alpha) -> int
    Returns dict node -> rank (or None for infinity if capped).
    """
    memo = {}
    def rk(node):
        if node in memo:
            return memo[node]
        children = tree.get(node, [])
        if not children:
            memo[node] = 0
            return 0
        child_ranks = [(lbl, rk(ch)) for lbl, ch in children]
        # Find least alpha >= 0 (up to cap if given)
        max_try = cap if cap is not None else 10000
        for alpha in range(max_try + 1):
            ok = True
            for lbl, cr in child_ranks:
                if cr is None:
                    ok = False
                    break
                w = weight_fn(node, lbl, alpha) + shift_rhs
                if strict:
                    if not (cr < w):
                        ok = False
                        break
                else:
                    if not (cr <= w):
                        ok = False
                        break
            if ok:
                memo[node] = alpha
                return alpha
        memo[node] = None  # infinity
        return None
    for n in tree:
        rk(n)
    return memo

# 1. Absorbing ceiling counterexample for 47 §6:
# Chain of length H = 20, k = 5.
# Weight system 1 (mimics e([w].u) on T_k^{e(X)}): agrees with system 2 on < k, moves k -> k+2.
# Weight system 2 (mimics (v o [w]).u on T_D): agrees on < k, fixes k -> k.
# Even include nontrivial movement below k (e.g., moves 2 -> 3)!
k = 5
H = 20
chain = {i: [('e', i + 1)] for i in range(H)}
chain[H] = []

def w_e(node, lbl, alpha):
    if alpha < k:
        return alpha + 1 if alpha == 2 else alpha
    return alpha + 2  # moves k and above

def w_d(node, lbl, alpha):
    if alpha < k:
        return alpha + 1 if alpha == 2 else alpha
    return alpha  # fixes k and above

r_e_uncapped = compute_weighted_rank(chain, w_e, cap=None)
r_d_uncapped = compute_weighted_rank(chain, w_d, cap=None)
r_e_capped = compute_weighted_rank(chain, w_e, cap=k)
r_d_capped = compute_weighted_rank(chain, w_d, cap=k)

print("=== Test 1: Absorbing Ceiling Counterexample (k=5, H=20) ===")
print(f"Note: w_e(alpha) == w_d(alpha) for ALL alpha < {k}:",
      all(w_e(0, 'e', a) == w_d(0, 'e', a) for a in range(k)))
print(f"Uncapped r_e(root) = {r_e_uncapped[0]} (absorbed at k={k}!)")
print(f"Uncapped r_d(root) = {r_d_uncapped[0]} (climbs to H-1={H-1} because 2->3 absorbs 1? Wait let's inspect!)")
print(f"Capped (at k={k}) r_e(root) = {r_e_capped[0]}, r_d(root) = {r_d_capped[0]}")
print("Full profile r_e_uncapped:", [r_e_uncapped[i] for i in range(H + 1)])
print("Full profile r_d_uncapped:", [r_d_uncapped[i] for i in range(H + 1)])

# Wait! Notice what happened with alpha == 2 -> 3: alpha == 2 ALSO became an absorbing ceiling!
# That confirms our observation: ANY alpha where ALL edges satisfy w(alpha) > alpha is an absorbing ceiling!
# Now test where edges below k have DIFFERENT moving points (so no single alpha < k is moved by ALL edges),
# while ALL edges move k under w_e and fix k under w_d:
def w_e_varied(node, lbl, alpha):
    if alpha < k:
        # Only move alpha == (node % (k - 1)), never moving all edges at same alpha < k
        return alpha + 1 if alpha == (node % (k - 1)) else alpha
    return alpha + 2

def w_d_varied(node, lbl, alpha):
    if alpha < k:
        return alpha + 1 if alpha == (node % (k - 1)) else alpha
    return alpha

r_e2 = compute_weighted_rank(chain, w_e_varied, cap=None)
r_d2 = compute_weighted_rank(chain, w_d_varied, cap=None)
r_e2_cap = compute_weighted_rank(chain, w_e_varied, cap=k)
r_d2_cap = compute_weighted_rank(chain, w_d_varied, cap=k)

print("\n=== Test 2: Varied movement below k, universal movement of k under w_e ===")
print(f"w_e_varied == w_d_varied on < {k}:",
      all(w_e_varied(n, 'e', a) == w_d_varied(n, 'e', a) for n in range(H) for a in range(k)))
print(f"Uncapped r_e(root) = {r_e2[0]}, r_d(root) = {r_d2[0]}")
print(f"Capped   r_e(root) = {r_e2_cap[0]}, r_d(root) = {r_d2_cap[0]}")
print("Profile r_e:", [r_e2[i] for i in range(H + 1)])
print("Profile r_d:", [r_d2[i] for i in range(H + 1)])

# Find maximal w* with r_d >= k:
max_w_star = max(n for n in range(H + 1) if r_d2[n] >= k)
print(f"Maximal node w* with r_d(w*) >= k: node {max_w_star}, r_d(w*) = {r_d2[max_w_star]}, child r_d = {r_d2[max_w_star+1]}")

# 3. Check non-strict (<=) or shift_rhs=+1 collapse:
r_nonstrict = compute_weighted_rank(chain, w_d_varied, cap=None, strict=False)
r_shift1 = compute_weighted_rank(chain, w_d_varied, cap=None, strict=True, shift_rhs=1)
print("\n=== Test 3: Collapse of non-strict / RHS+1 ===")
print(f"Non-strict (<=) root rank: {r_nonstrict[0]} (all nodes: {set(r_nonstrict.values())})")
print(f"RHS + 1 (< f(a)+1) root rank: {r_shift1[0]} (all nodes: {set(r_shift1.values())})")
