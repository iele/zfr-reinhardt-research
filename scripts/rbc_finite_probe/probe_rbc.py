#!/usr/bin/env python3
"""
Surgical Probe 3: Fast Pure-Python CDCL SAT / MUS Finite-Model Falsifier
for rBC-Specific Axioms (Abstractions 1, 2, and 3).

Strict safeguards:
  - Independent ground-truth semantic verifier for EVERY SAT countermodel.
  - Deletion-based MUS (Minimal Unsatisfiable Subset) extractor for EVERY UNSAT,
    certifying that removing ANY single axiom group yields an independently
    verified SAT model.
  - Explicit separation of uncut finite-cardinality artifacts from genuine
    zf-readback layered structural obstructions.
"""

from itertools import combinations, product
import random
import time


# =============================================================================
# 0. PURE-PYTHON CDCL SAT SOLVER WITH INCREMENTAL ASSUMPTIONS & MUS EXTRACTOR
# =============================================================================

class CDCLSolver:
    """Compact, verified 2-watched-literal CDCL SAT solver with assumptions."""

    def __init__(self):
        self.num_vars = 0
        self.clauses = []          # list of lists of nonzero int literals
        self.watches = {}          # lit -> list of clause indices
        self.base_units = []       # level-0 unit literals
        self.base_unsat = False
        self.activity = [0.0]      # 1-indexed
        self.var_inc = 1.0
        self.groups = {}           # group_name -> selector var (>0)
        self.group_clauses = {}    # group_name -> list of raw clauses (for debug)

    def new_var(self):
        self.num_vars += 1
        v = self.num_vars
        self.watches[v] = []
        self.watches[-v] = []
        self.activity.append(0.0)
        return v

    def get_group_var(self, group):
        if group not in self.groups:
            self.groups[group] = self.new_var()
            self.group_clauses[group] = []
        return self.groups[group]

    def add_clause(self, lits, group=None):
        """Add clause (list of nonzero ints). If group is set, guard by selector."""
        # Deduplicate & drop tautologies
        s = set()
        for l in lits:
            if -l in s:
                return
            s.add(l)
        if group is not None:
            self.group_clauses.setdefault(group, []).append(list(s))
            gvar = self.get_group_var(group)
            if gvar in s:
                return
            s.add(-gvar)
        cl = list(s)
        if len(cl) == 0:
            self.base_unsat = True
            return
        if len(cl) == 1:
            self.base_units.append(cl[0])
            return
        idx = len(self.clauses)
        self.clauses.append(cl)
        self.watches[cl[0]].append(idx)
        self.watches[cl[1]].append(idx)

    # Encoding helpers
    def add_at_most_one(self, lits, group=None):
        if len(lits) <= 4:
            for i in range(len(lits)):
                for j in range(i + 1, len(lits)):
                    self.add_clause([-lits[i], -lits[j]], group=group)
        else:
            # Commander / sequential counter
            s = [self.new_var() for _ in range(len(lits) - 1)]
            self.add_clause([-lits[0], s[0]], group=group)
            for i in range(1, len(lits) - 1):
                self.add_clause([-lits[i], s[i]], group=group)
                self.add_clause([-s[i - 1], s[i]], group=group)
                self.add_clause([-lits[i], -s[i - 1]], group=group)
            self.add_clause([-lits[-1], -s[-1]], group=group)

    def add_exactly_one(self, lits, group=None):
        self.add_clause(list(lits), group=group)
        self.add_at_most_one(lits, group=group)

    def add_at_least_k(self, lits, k, group=None):
        n = len(lits)
        if k <= 0:
            return
        if k > n:
            self.add_clause([], group=group)
            return
        if k == 1:
            self.add_clause(list(lits), group=group)
            return
        if k == n:
            for l in lits:
                self.add_clause([l], group=group)
            return
        # Sequential counter for sum(lits) >= k <=> sum(-lits) <= n - k
        self.add_at_most_k([-l for l in lits], n - k, group=group)

    def add_at_most_k(self, lits, k, group=None):
        n = len(lits)
        if k >= n:
            return
        if k < 0:
            self.add_clause([], group=group)
            return
        if k == 0:
            for l in lits:
                self.add_clause([-l], group=group)
            return
        if k == 1:
            self.add_at_most_one(lits, group=group)
            return
        # Sinz sequential counter
        s = [[self.new_var() for _ in range(k)] for _ in range(n - 1)]
        self.add_clause([-lits[0], s[0][0]], group=group)
        for j in range(1, k):
            self.add_clause([-s[0][j]], group=group)
        for i in range(1, n - 1):
            self.add_clause([-lits[i], s[i][0]], group=group)
            self.add_clause([-s[i - 1][0], s[i][0]], group=group)
            for j in range(1, k):
                self.add_clause([-lits[i], -s[i - 1][j - 1], s[i][j]], group=group)
                self.add_clause([-s[i - 1][j], s[i][j]], group=group)
            self.add_clause([-lits[i], -s[i - 1][k - 1]], group=group)
        self.add_clause([-lits[n - 1], -s[n - 2][k - 1]], group=group)

    def add_equiv(self, a, b, group=None):
        self.add_clause([-a, b], group=group)
        self.add_clause([a, -b], group=group)

    def add_and_def(self, y, lits, group=None):
        """y <-> AND(lits)"""
        for l in lits:
            self.add_clause([-y, l], group=group)
        self.add_clause([y] + [-l for l in lits], group=group)

    def add_or_def(self, y, lits, group=None):
        """y <-> OR(lits)"""
        self.add_clause([-y] + list(lits), group=group)
        for l in lits:
            self.add_clause([y, -l], group=group)

    def _bump(self, v):
        self.activity[v] += self.var_inc
        if self.activity[v] > 1e100:
            for i in range(1, self.num_vars + 1):
                self.activity[i] *= 1e-100
            self.var_inc *= 1e-100

    def solve(self, active_groups=None, extra_assumptions=None):
        """Return dict {var: bool} if SAT, else None."""
        if self.base_unsat:
            return None

        assumptions = []
        if active_groups is None:
            active_set = set(self.groups.keys())
        else:
            active_set = set(active_groups)
        for g in sorted(active_set):
            if g in self.groups:
                assumptions.append(self.groups[g])
        if extra_assumptions:
            assumptions.extend(extra_assumptions)

        n = self.num_vars
        val = [0] * (n + 1)        # 0 unassigned, 1 True, -1 False
        level = [0] * (n + 1)
        reason = [None] * (n + 1)  # clause index or None
        trail = []
        trail_lim = []
        qhead = 0

        def lit_val(l):
            v = val[abs(l)]
            return v if l > 0 else -v

        def enqueue(l, r=None):
            v = abs(l)
            s = 1 if l > 0 else -1
            if val[v] != 0:
                return val[v] == s
            val[v] = s
            level[v] = len(trail_lim)
            reason[v] = r
            trail.append(l)
            return True

        def backtrack(bt_lvl):
            nonlocal qhead
            while len(trail_lim) > bt_lvl:
                lim = trail_lim.pop()
                while len(trail) > lim:
                    l = trail.pop()
                    v = abs(l)
                    val[v] = 0
                    reason[v] = None
            qhead = len(trail)

        def propagate():
            nonlocal qhead
            clauses = self.clauses
            watches = self.watches
            while qhead < len(trail):
                p = trail[qhead]
                qhead += 1
                false_lit = -p
                wlist = watches[false_lit]
                i = 0
                wlen = len(wlist)
                while i < wlen:
                    cidx = wlist[i]
                    cl = clauses[cidx]
                    if cl[0] == false_lit:
                        cl[0], cl[1] = cl[1], cl[0]
                    # Now cl[1] == false_lit
                    if lit_val(cl[0]) == 1:
                        i += 1
                        continue
                    found = False
                    for j in range(2, len(cl)):
                        if lit_val(cl[j]) != -1:
                            cl[1], cl[j] = cl[j], cl[1]
                            watches[cl[1]].append(cidx)
                            wlen -= 1
                            wlist[i] = wlist[wlen]
                            wlist.pop()
                            found = True
                            break
                    if found:
                        continue
                    # Unit or conflict on cl[0]
                    if lit_val(cl[0]) == -1:
                        return cidx
                    enqueue(cl[0], cidx)
                    i += 1
            return None

        def analyze(confl_idx):
            curr_lvl = len(trail_lim)
            seen = [False] * (n + 1)
            learned = [0]  # placeholder for UIP
            counter = 0
            p = None
            c = self.clauses[confl_idx]
            idx = len(trail) - 1
            while True:
                start = 0 if p is None else 1
                for j in range(start, len(c)):
                    q = c[j]
                    vq = abs(q)
                    if not seen[vq] and level[vq] > 0:
                        seen[vq] = True
                        self._bump(vq)
                        if level[vq] == curr_lvl:
                            counter += 1
                        else:
                            learned.append(q)
                while not seen[abs(trail[idx])]:
                    idx -= 1
                p = trail[idx]
                idx -= 1
                seen[abs(p)] = False
                counter -= 1
                if counter == 0:
                    break
                r_idx = reason[abs(p)]
                c = self.clauses[r_idx]
            learned[0] = -p
            if len(learned) == 1:
                bt_lvl = 0
            else:
                max_i = 1
                max_l = level[abs(learned[1])]
                for i in range(2, len(learned)):
                    li = level[abs(learned[i])]
                    if li > max_l:
                        max_l = li
                        max_i = i
                learned[1], learned[max_i] = learned[max_i], learned[1]
                bt_lvl = max_l
            self.var_inc *= 1.05
            return learned, bt_lvl

        # Enqueue base level-0 units
        for u in self.base_units:
            if not enqueue(u, None):
                self.base_unsat = True
                return None

        conflicts = 0
        while True:
            confl = propagate()
            if confl is not None:
                conflicts += 1
                curr_lvl = len(trail_lim)
                if curr_lvl == 0:
                    self.base_unsat = True
                    return None
                learned, bt_lvl = analyze(confl)
                backtrack(bt_lvl)
                if len(learned) == 1:
                    self.base_units.append(learned[0])
                    if not enqueue(learned[0], None):
                        self.base_unsat = True
                        return None
                else:
                    cidx = len(self.clauses)
                    self.clauses.append(learned)
                    self.watches[learned[0]].append(cidx)
                    self.watches[learned[1]].append(cidx)
                    enqueue(learned[0], cidx)
            else:
                # Satisfy assumptions first
                decided = False
                while len(trail_lim) < len(assumptions):
                    a = assumptions[len(trail_lim)]
                    av = lit_val(a)
                    if av == -1:
                        return None  # UNSAT under assumptions
                    trail_lim.append(len(trail))
                    if av == 0:
                        enqueue(a, None)
                        decided = True
                        break
                if decided:
                    continue
                # Pick highest-activity unassigned variable
                best_v = 0
                best_act = -1.0
                act = self.activity
                for v in range(1, n + 1):
                    if val[v] == 0 and act[v] > best_act:
                        best_act = act[v]
                        best_v = v
                if best_v == 0:
                    return {v: (val[v] == 1) for v in range(1, n + 1)}
                trail_lim.append(len(trail))
                enqueue(best_v, None)

    def find_mus(self, active_groups):
        """Deletion-based Minimal Unsatisfiable Subset (MUS) of axiom groups.
        Returns (mus_list, witness_models_dict) where for every g in mus_list,
        witness_models_dict[g] is a verified SAT model of mus_list \\ {g}.
        """
        core = list(active_groups)
        assert self.solve(core) is None, "find_mus called on SAT instance!"
        witnesses = {}
        for g in list(core):
            trial = [x for x in core if x != g]
            m = self.solve(trial)
            if m is None:
                core = trial
            else:
                witnesses[g] = m
        # Re-certify witness for every element of final minimal core
        final_witnesses = {}
        for g in core:
            trial = [x for x in core if x != g]
            m = self.solve(trial)
            assert m is not None, f"MUS minimality failed on {g}"
            final_witnesses[g] = m
        return core, final_witnesses


def verify_solver_self_test():
    """Verify CDCLSolver + MUS against brute force on 80 random 3-SAT formulas."""
    rng = random.Random(20261228)
    sat_cnt = 0
    unsat_cnt = 0
    for trial in range(80):
        nv = 7
        nc = rng.randint(20, 38)
        raw = []
        s = CDCLSolver()
        for _ in range(nv):
            s.new_var()
        for ci in range(nc):
            vs = rng.sample(range(1, nv + 1), 3)
            cl = [v if rng.random() < 0.5 else -v for v in vs]
            raw.append(cl)
            s.add_clause(cl, group=f"c{ci}")
        # Brute force
        bf_sat = False
        for mask in range(1 << nv):
            ok = True
            for cl in raw:
                if not any(((mask >> (abs(l) - 1)) & 1) == (1 if l > 0 else 0) for l in cl):
                    ok = False
                    break
            if ok:
                bf_sat = True
                break
        groups = [f"c{ci}" for ci in range(nc)]
        res = s.solve(groups)
        assert (res is not None) == bf_sat, f"Mismatch on trial {trial}"
        if res is not None:
            sat_cnt += 1
            for cl in raw:
                assert any(res[abs(l)] == (l > 0) for l in cl)
        else:
            unsat_cnt += 1
            if unsat_cnt <= 5:
                mus, wits = s.find_mus(groups)
                assert len(mus) >= 2
                for g in mus:
                    sub = [raw[int(x[1:])] for x in mus if x != g]
                    for cl in sub:
                        assert any(wits[g][abs(l)] == (l > 0) for l in cl)
    return sat_cnt, unsat_cnt


# =============================================================================
# 1. ABSTRACTION 1: ULTRAFILTER SPACE + KETONEN ORDER + PURITZ + EMBEDDINGS
# =============================================================================

def solve_abstraction_1(
    n0, n1, num_emb, width,
    injective=True,
    order_reflecting=True,
    pair_fixing=False,
    single_fixing=True,
    all_movable=True,
    monoid_n2=None,          # If set (e.g. n2 > n1), 3-layer A0 c A1 c A2 + composition
    monoid_mode="zf_layered",
    successor_rigid=False,   # Require e fixes u <-> e fixes immediate successor
    coupled_filter_ext=False,# Couple with c=2 filter-extension + Puritz (r=3, B) ceiling
    force_reg_base=False,    # Force a (c=2 IP, r=3 disjoint) B-family in S (shadow of Lemma 0)
    equivariant_uf=False,    # Distinct ultrafilters separated on S + equivariant e_S action
    puritz_B=3,
):
    """
    Encode Abstraction 1 into CDCLSolver with named axiom groups.
    A0 = {0, ..., n0-1}, A1 = {0, ..., n1-1} (total uncut iff n0 == n1).
    If monoid_n2 is given, A2 = {0, ..., monoid_n2-1}, and each embedding maps
    A1 -> A2 while preserving A0 -> A1 (or composition e_a o e_b is represented).
    """
    s = CDCLSolver()
    dom_n = n1 if monoid_n2 is None else monoid_n2
    emb_dom = n0 if monoid_n2 is None else n1
    emb_cod = n1 if monoid_n2 is None else monoid_n2

    # Ketonen strict order lt[u][v] for u, v in range(dom_n)
    lt = [[s.new_var() for _ in range(dom_n)] for _ in range(dom_n)]
    # Embeddings: f[e][u][v] means e(u) = v for u in [0..emb_dom-1], v in [0..emb_cod-1]
    f = [[[s.new_var() for _ in range(emb_cod)] for _ in range(emb_dom)]
         for _ in range(num_emb)]

    # --- Group: PO_Strict (irreflexive + asymmetric + transitive) ---
    for u in range(dom_n):
        s.add_clause([-lt[u][u]], group="PO_Strict")
    for u in range(dom_n):
        for v in range(dom_n):
            if u == v:
                continue
            s.add_clause([-lt[u][v], -lt[v][u]], group="PO_Strict")
            for w in range(dom_n):
                if w == u or w == v:
                    continue
                s.add_clause([-lt[u][v], -lt[v][w], lt[u][w]], group="PO_Strict")

    # --- Group: Ketonen_Width (no antichain of size width + 1 in dom_n) ---
    if width < dom_n:
        for sub in combinations(range(dom_n), width + 1):
            cl = []
            for a, b in combinations(sub, 2):
                cl.append(lt[a][b])
                cl.append(lt[b][a])
            s.add_clause(cl, group="Ketonen_Width")

    # --- Group: Emb_Func (each e is a well-defined function emb_dom -> emb_cod) ---
    for e in range(num_emb):
        for u in range(emb_dom):
            s.add_exactly_one(f[e][u], group="Emb_Func")

    # --- Group: Emb_Injective ---
    if injective:
        for e in range(num_emb):
            for v in range(emb_cod):
                s.add_at_most_one([f[e][u][v] for u in range(emb_dom)], group="Emb_Injective")

    # --- Group: Emb_OrderPres (u <_k v -> e(u) <_k e(v); and <- if order_reflecting) ---
    for e in range(num_emb):
        for u in range(emb_dom):
            for u2 in range(emb_dom):
                if u == u2:
                    continue
                for v in range(emb_cod):
                    for v2 in range(emb_cod):
                        s.add_clause([-lt[u][u2], -f[e][u][v], -f[e][u2][v2], lt[v][v2]],
                                     group="Emb_OrderPres")
                        if order_reflecting:
                            s.add_clause([lt[u][u2], -f[e][u][v], -f[e][u2][v2], -lt[v][v2]],
                                         group="Emb_OrderRefl")

    # --- Group: Move_Increases_Rank (e(u) != u -> u <_k e(u)) ---
    for e in range(num_emb):
        for u in range(emb_dom):
            for v in range(emb_cod):
                if v != u:
                    s.add_clause([-f[e][u][v], lt[u][v]], group="Move_Increases_Rank")

    # Helper vars: moved[e][u] <-> NOT f[e][u][u] (for u in A0)
    moved = [[s.new_var() for _ in range(n0)] for _ in range(num_emb)]
    for e in range(num_emb):
        for u in range(n0):
            s.add_equiv(moved[e][u], -f[e][u][u], group="Aux_Defs")

    # --- Group: NonTrivial_Each_E (no single e fixes all of A0) ---
    for e in range(num_emb):
        s.add_clause([moved[e][u] for u in range(n0)], group="NonTrivial_Each_E")

    # --- Group: Single_Param_Fixing ---
    if single_fixing:
        for u in range(n0):
            # Exists e fixing u (and since NonTrivial_Each_E holds, e moves something in A0)
            s.add_clause([f[e][u][u] for e in range(num_emb)], group="Single_Param_Fixing")

    # --- Group: Pair_Param_Fixing ---
    if pair_fixing:
        for u, u2 in combinations(range(n0), 2):
            w_vars = []
            for e in range(num_emb):
                w = s.new_var()
                s.add_and_def(w, [f[e][u][u], f[e][u2][u2]], group="Pair_Param_Fixing")
                w_vars.append(w)
            s.add_clause(w_vars, group="Pair_Param_Fixing")

    # --- Group: All_Movable (every u in A0 is moved by some e) ---
    if all_movable:
        for u in range(n0):
            s.add_clause([moved[e][u] for e in range(num_emb)], group="All_Movable")

    # --- Group: Layered_Monoid_Comp ---
    # monoid_mode == "closed_A1": forces E o E <= E inside A1 (exposes finite-chain artifact!)
    # monoid_mode == "zf_layered": E_base = {0..num_emb-1} maps A0->A1 and A1->A2;
    #   compositions e1 o e2 on A0 land in A2 and satisfy order-embedding + move-increases-rank!
    if monoid_n2 is not None:
        if monoid_mode == "closed_A1":
            for e in range(num_emb):
                for u in range(n0):
                    for v in range(n1, monoid_n2):
                        s.add_clause([-f[e][u][v]], group="Layer_Bound_A0_to_A1")
            for e1 in range(num_emb):
                for e2 in range(num_emb):
                    eq_e3 = []
                    for e3 in range(num_emb):
                        ok = s.new_var()
                        eq_e3.append(ok)
                        for u in range(n0):
                            for mid in range(n1):
                                for dst in range(monoid_n2):
                                    s.add_clause(
                                        [-ok, -f[e2][u][mid], -f[e1][mid][dst], f[e3][u][dst]],
                                        group="Monoid_Comp_ClosedA1"
                                    )
                    s.add_clause(eq_e3, group="Monoid_Comp_ClosedA1")
        elif monoid_mode == "zf_layered":
            # E_base maps A0 -> A1 (and A1 -> A2); compositions A0 -> A2 automatically exist!
            for e in range(num_emb):
                for u in range(n0):
                    for v in range(n1, monoid_n2):
                        s.add_clause([-f[e][u][v]], group="Layer_Bound_A0_to_A1")
            # Also require each u in A1 is moved by some e in E_base? No, A1 is intermediate,
            # require E_base extends cleanly A1 -> A2 preserving order & movement-increases-rank
            # (already enforced on emb_dom=n1 -> emb_cod=n2!), and verify every composition
            # e1 o e2 : A0 -> A2 is an injective order-embedding with u != comp(u) => u <_k comp(u)!

    # --- Group: Successor_Rigidity (0 has immediate successor 1 in A1: 0 <_k 1,
    #     no z in A1 with 0 <_k z <_k 1, and e fixes 0 <-> e fixes 1) ---
    if successor_rigid:
        s.add_clause([lt[0][1]], group="Succ_Rigid")
        for z in range(dom_n):
            if z != 0 and z != 1:
                s.add_clause([-lt[0][z], -lt[z][1]], group="Succ_Rigid")
        for e in range(num_emb):
            s.add_equiv(f[e][0][0], f[e][1][1], group="Succ_Rigid")

    # --- Optional Group: Coupled Filter-Extension (c=2) + Puritz No-(3, B)-Regularity ---
    # Represent a finite algebra of sets S_0..S_{M-1} with complement pairs (2i, 2i+1),
    # pairwise compatibility inc2[a][b] and triplewise compatibility inc3[a][b][c],
    # plus ultrafilter membership mem[u][a] (a in U_u).
    mem = None
    inc2 = None
    inc3 = None
    M_pairs = puritz_B  # M_pairs pairs of complementary sets => 2*M_pairs sets
    if coupled_filter_ext:
        M = 2 * M_pairs
        mem = [[s.new_var() for _ in range(M)] for _ in range(dom_n)]
        # Symmetric compatibility hypergraph on {0..M-1}
        inc2 = [[s.new_var() for _ in range(M)] for _ in range(M)]
        inc3 = [[[s.new_var() for _ in range(M)] for _ in range(M)] for _ in range(M)]

        # Complement sets (2i, 2i+1) are disjoint: not inc2[2i][2i+1]
        for i in range(M_pairs):
            a, b = 2 * i, 2 * i + 1
            s.add_clause([-inc2[a][b]], group="Filter_Alg")
            s.add_clause([-inc2[b][a]], group="Filter_Alg")
        for a in range(M):
            s.add_clause([inc2[a][a]], group="Filter_Alg")
            for b in range(M):
                s.add_equiv(inc2[a][b], inc2[b][a], group="Filter_Alg")
                for c in range(M):
                    # Triplewise nonempty -> pairwise nonempty
                    s.add_clause([-inc3[a][b][c], inc2[a][b]], group="Filter_Alg")
                    s.add_clause([-inc3[a][b][c], inc2[a][c]], group="Filter_Alg")
                    s.add_clause([-inc3[a][b][c], inc2[b][c]], group="Filter_Alg")

        # Each u in U is a c=2-complete ultrafilter trace: decides complements & 2-IP
        for u in range(dom_n):
            for i in range(M_pairs):
                a, b = 2 * i, 2 * i + 1
                s.add_exactly_one([mem[u][a], mem[u][b]], group="UF_Trace")
            for a, b in combinations(range(M), 2):
                s.add_clause([-mem[u][a], -mem[u][b], inc2[a][b]], group="UF_Trace")

        # Filter-Extension: for every B-tuple choosing 1 from each pair (2i or 2i+1),
        # if pairwise compatible (2-IP), some u in U extends it!
        for choice in product(*[(2 * i, 2 * i + 1) for i in range(M_pairs)]):
            pair_ok = [inc2[a][b] for a, b in combinations(choice, 2)]
            ext_u = []
            for u in range(dom_n):
                w = s.new_var()
                s.add_and_def(w, [mem[u][a] for a in choice], group="Filter_Ext")
                ext_u.append(w)
            # AND(pair_ok) -> OR(ext_u)
            s.add_clause([-l for l in pair_ok] + ext_u, group="Filter_Ext")

        # Puritz Ceiling: NO u in U contains B sets (here, choice of B sets) that are
        # 3-wise disjoint (every triple has not inc3)!
        for u in range(dom_n):
            for sub in combinations(range(M), puritz_B):
                # NOT(all in u AND all triples empty)
                # <=> OR(not mem[u][a]) OR OR(inc3[a][b][c])
                triples = [inc3[a][b][c] for a, b, c in combinations(sub, 3)]
                s.add_clause([-mem[u][a] for a in sub] + triples, group="Puritz_NoReg")

        if force_reg_base:
            # Explicitly plant a (c=2 IP, r=3 disjoint) B-family: sets {0, 2, 4, ...}
            evens = [2 * i for i in range(puritz_B)]
            for a, b in combinations(evens, 2):
                s.add_clause([inc2[a][b]], group="Planted_RegBase")
            for a, b, c in combinations(evens, 3):
                s.add_clause([-inc3[a][b][c]], group="Planted_RegBase")

        es_map = None
        if equivariant_uf:
            # Distinct ultrafilters u1 != u2 in dom_n have distinct traces on S (Hausdorff)
            for u1, u2 in combinations(range(dom_n), 2):
                diffs = []
                for i in range(M_pairs):
                    a = 2 * i
                    d = s.new_var()
                    # d <-> mem[u1][a] XOR mem[u2][a]
                    s.add_clause([-d, mem[u1][a], mem[u2][a]], group="UF_Hausdorff")
                    s.add_clause([-d, -mem[u1][a], -mem[u2][a]], group="UF_Hausdorff")
                    s.add_clause([d, -mem[u1][a], mem[u2][a]], group="UF_Hausdorff")
                    s.add_clause([d, mem[u1][a], -mem[u2][a]], group="UF_Hausdorff")
                    diffs.append(d)
                s.add_clause(diffs, group="UF_Hausdorff")
            # Each e induces complement-preserving map e_S: S -> S with
            # mem[u][a] <-> mem[e(u)][e_S(a)] for u in A0
            es_map = [[[s.new_var() for _ in range(M)] for _ in range(M)] for _ in range(num_emb)]
            for e in range(num_emb):
                for a in range(M):
                    s.add_exactly_one(es_map[e][a], group="UF_Equivariance")
                for i in range(M_pairs):
                    a, na = 2 * i, 2 * i + 1
                    for b in range(M):
                        nb = b ^ 1
                        s.add_equiv(es_map[e][a][b], es_map[e][na][nb], group="UF_Equivariance")
                # Equivariance: f[e][u][v] & es_map[e][a][b] -> (mem[u][a] <-> mem[v][b])
                for u in range(n0):
                    for v in range(emb_cod):
                        for a in range(M):
                            for b in range(M):
                                s.add_clause(
                                    [-f[e][u][v], -es_map[e][a][b], -mem[u][a], mem[v][b]],
                                    group="UF_Equivariance"
                                )
                                s.add_clause(
                                    [-f[e][u][v], -es_map[e][a][b], mem[u][a], -mem[v][b]],
                                    group="UF_Equivariance"
                                )

    groups = sorted(s.groups.keys())
    model = s.solve(groups)
    if model is None:
        mus, _ = s.find_mus(groups)
        return False, {"mus": mus, "vars": s.num_vars, "clauses": len(s.clauses)}

    # Independent ground-truth semantic verification!
    lt_rel = {(u, v) for u in range(dom_n) for v in range(dom_n) if model[lt[u][v]]}
    embs = []
    for e in range(num_emb):
        mp = {}
        for u in range(emb_dom):
            outs = [v for v in range(emb_cod) if model[f[e][u][v]]]
            assert len(outs) == 1
            mp[u] = outs[0]
        embs.append(mp)

    # Check PO_Strict
    for u in range(dom_n):
        assert (u, u) not in lt_rel
    for u in range(dom_n):
        for v in range(dom_n):
            for w in range(dom_n):
                if (u, v) in lt_rel and (v, w) in lt_rel:
                    assert (u, w) in lt_rel
    # Check Ketonen_Width
    if width < dom_n:
        for sub in combinations(range(dom_n), width + 1):
            assert any((a, b) in lt_rel or (b, a) in lt_rel for a, b in combinations(sub, 2))
    # Check Embeddings
    for mp in embs:
        if injective:
            assert len(set(mp.values())) == emb_dom
        for u in range(emb_dom):
            if mp[u] != u:
                assert (u, mp[u]) in lt_rel
            for u2 in range(emb_dom):
                if u != u2:
                    if (u, u2) in lt_rel:
                        assert (mp[u], mp[u2]) in lt_rel
                    elif order_reflecting:
                        assert (mp[u], mp[u2]) not in lt_rel
        assert any(mp[u] != u for u in range(n0))
    if single_fixing:
        for u in range(n0):
            assert any(mp[u] == u for mp in embs)
    if pair_fixing:
        for u, u2 in combinations(range(n0), 2):
            assert any(mp[u] == u and mp[u2] == u2 for mp in embs)
    if all_movable:
        for u in range(n0):
            assert any(mp[u] != u for mp in embs)
    if monoid_n2 is not None:
        for mp in embs:
            assert all(mp[u] < n1 for u in range(n0))
        for mp1 in embs:
            for mp2 in embs:
                comp = {u: mp1[mp2[u]] for u in range(n0)}
                if monoid_mode == "closed_A1":
                    assert any(all(mp3[u] == comp[u] for u in range(n0)) for mp3 in embs)
                else:
                    # Verify every pairwise composition A0 -> A2 is an injective order-embedding
                    # satisfying movement-increases-rank!
                    assert len(set(comp.values())) == n0
                    for u in range(n0):
                        if comp[u] != u:
                            assert (u, comp[u]) in lt_rel
                        for u2 in range(n0):
                            if u != u2:
                                assert ((u, u2) in lt_rel) == ((comp[u], comp[u2]) in lt_rel)
    if successor_rigid:
        assert (0, 1) in lt_rel
        assert not any((0, z) in lt_rel and (z, 1) in lt_rel for z in range(dom_n))
        for mp in embs:
            assert (mp[0] == 0) == (mp[1] == 1)
    if coupled_filter_ext:
        M = 2 * M_pairs
        for u in range(dom_n):
            for i in range(M_pairs):
                assert model[mem[u][2 * i]] != model[mem[u][2 * i + 1]]
            for a, b in combinations(range(M), 2):
                if model[mem[u][a]] and model[mem[u][b]]:
                    assert model[inc2[a][b]]
        for choice in product(*[(2 * i, 2 * i + 1) for i in range(M_pairs)]):
            if all(model[inc2[a][b]] for a, b in combinations(choice, 2)):
                assert any(all(model[mem[u][a]] for a in choice) for u in range(dom_n))
        for u in range(dom_n):
            for sub in combinations(range(M), puritz_B):
                if all(model[mem[u][a]] for a in sub):
                    assert any(model[inc3[a][b][c]] for a, b, c in combinations(sub, 3))
        if equivariant_uf:
            traces = [tuple(model[mem[u][2 * i]] for i in range(M_pairs)) for u in range(dom_n)]
            assert len(set(traces)) == dom_n
            for e in range(num_emb):
                sm = {a: [b for b in range(M) if model[es_map[e][a][b]]][0] for a in range(M)}
                for i in range(M_pairs):
                    assert sm[2 * i + 1] == (sm[2 * i] ^ 1)
                for u in range(n0):
                    v = embs[e][u]
                    for a in range(M):
                        assert model[mem[u][a]] == model[mem[v][sm[a]]]

    return True, {
        "lt": sorted(lt_rel),
        "embs": embs,
        "vars": s.num_vars,
        "clauses": len(s.clauses),
    }


# =============================================================================
# 2. ABSTRACTION 2: DOUBLE-PARITY PI^m_n IDEAL GRID + SEP/RED CALCULUS
# =============================================================================

def solve_abstraction_2_ideals(
    m_vals=(1, 2, 3),
    n_vals=(0, 1, 2, 3),
    a0=2, r1=8, r2=2,
    parity_mode="n_mod_2",    # "n_mod_2" | "m_plus_n_plus_1" | "m_plus_n"
    limit_mode="strict",      # "strict" (I^m_nmax cneq I^{m+1}_0) | "eq_trunc" (I^{m+1}_0 = I^m_nmax)
    uncut=False,              # If True, single flat Boolean algebra P(X) (exposes finite artifact)
    strong_atomless=True,     # Atomless on BOTH B0->B1 and B1->B2
):
    """
    Encode 2D ideal grid I^m_n on 3-layer Boolean algebra B0 c B1 c B2 = P(X).
    Each ideal I^m_n is represented EXACTLY by its positive-atom support S(I^m_n)
    subset of atoms(B2), where A in I^+ <-> A cap S(I) != empty.
    """
    s = CDCLSolver()
    cells = [(m, n) for m in m_vals for n in n_vals]
    a1 = a0 * r1
    a2 = a1 * r2
    # Partition of atoms(B2):
    # B0 atom i0 owns B1 atoms [i0*r1 .. (i0+1)*r1 - 1]
    # B1 atom i1 owns B2 atoms [i1*r2 .. (i1+1)*r2 - 1]

    pos = {c: [s.new_var() for _ in range(a2)] for c in cells}

    # --- Group: Proper_Ideal (X not in I <=> S(I) != empty) ---
    for c in cells:
        s.add_clause(pos[c], group="Proper_Ideal")

    # --- Group: Monotonicity (I^m_n <= I^m_{n+1} <= I^{m+1}_0 <=> S shrinks) ---
    for idx in range(len(cells) - 1):
        c1, c2 = cells[idx], cells[idx + 1]
        for j in range(a2):
            s.add_clause([-pos[c2][j], pos[c1][j]], group="Monotonicity")

    # --- Group: Strict_Hierarchy (I^m_n cneq I^m_{n+1}, and strict/eq at m-jump) ---
    for idx in range(len(cells) - 1):
        c1, c2 = cells[idx], cells[idx + 1]
        is_m_jump = (c1[0] != c2[0])
        if is_m_jump and limit_mode == "eq_trunc":
            for j in range(a2):
                s.add_clause([-pos[c1][j], pos[c2][j]], group="Limit_TruncEq")
        else:
            # S(c2) strictly smaller than S(c1): exists j in S(c1) \ S(c2)
            diffs = []
            for j in range(a2):
                d = s.new_var()
                s.add_and_def(d, [pos[c1][j], -pos[c2][j]], group="Strict_Hierarchy")
                diffs.append(d)
            s.add_clause(diffs, group="Strict_Hierarchy")

    # Auxiliary variables for B1-atom positivity and B1-atom being a B2-atom of I
    b1_pos = {}
    b1_is_atom = {}
    b0_pos = {}
    for c in cells:
        b1_pos[c] = [s.new_var() for _ in range(a1)]
        b1_is_atom[c] = [s.new_var() for _ in range(a1)]
        b0_pos[c] = [s.new_var() for _ in range(a0)]
        for i1 in range(a1):
            sub = pos[c][i1 * r2:(i1 + 1) * r2]
            s.add_or_def(b1_pos[c][i1], sub, group="Aux_Defs")
            # |sub cap S| == 1 (exact I-atom in B1 against B2 splits)
            one_cases = []
            for k in range(r2):
                w = s.new_var()
                lits = [sub[k]] + [-sub[t] for t in range(r2) if t != k]
                s.add_and_def(w, lits, group="Aux_Defs")
                one_cases.append(w)
            s.add_or_def(b1_is_atom[c][i1], one_cases, group="Aux_Defs")
        for i0 in range(a0):
            sub1 = b1_pos[c][i0 * r1:(i0 + 1) * r1]
            s.add_or_def(b0_pos[c][i0], sub1, group="Aux_Defs")

    def is_atomic_cell(m, n):
        if parity_mode == "n_mod_2":
            return (n % 2) == 0
        elif parity_mode == "m_plus_n_plus_1":
            return ((m + n + 1) % 2) == 0
        elif parity_mode == "m_plus_n":
            return ((m + n) % 2) == 0
        raise ValueError(parity_mode)

    # --- Groups: Parity_Atomic & Parity_Atomless ---
    for c in cells:
        m, n = c
        atomic = is_atomic_cell(m, n)
        if uncut:
            # Uncut flat P(X): every positive B2-atom would have to split -> impossible
            if not atomic:
                # Atomless on flat P(X): no singleton can be positive -> pos[c][j] false
                for j in range(a2):
                    s.add_clause([-pos[c][j]], group=f"Atomless_Uncut_{m}_{n}")
        else:
            if atomic:
                # Every I-positive B0-atom contains a B1-atom that is an I-atom against B2
                for i0 in range(a0):
                    atoms_in_i0 = b1_is_atom[c][i0 * r1:(i0 + 1) * r1]
                    s.add_clause([-b0_pos[c][i0]] + atoms_in_i0, group=f"Atomic_{m}_{n}")
            else:
                # Every I-positive B0-atom splits into >= 2 I-positive B1-atoms
                for i0 in range(a0):
                    sub1 = b1_pos[c][i0 * r1:(i0 + 1) * r1]
                    # b0_pos -> at least 2 of sub1 are True
                    # Equivalently: for each k, b0_pos & sub1[k] -> OR_{t!=k} sub1[t]
                    for k in range(r1):
                        others = [sub1[t] for t in range(r1) if t != k]
                        s.add_clause([-b0_pos[c][i0], -sub1[k]] + others,
                                     group=f"Atomless_{m}_{n}")
                if strong_atomless:
                    # Every I-positive B1-atom ALSO splits in B2 (|sub cap S| != 1)
                    for i1 in range(a1):
                        s.add_clause([-b1_is_atom[c][i1]], group=f"Atomless_{m}_{n}")

    groups = sorted(s.groups.keys())
    model = s.solve(groups)
    if model is None:
        mus, _ = s.find_mus(groups)
        return False, {"mus": mus, "vars": s.num_vars, "clauses": len(s.clauses)}

    # Independent ground-truth semantic verification!
    supp = {c: {j for j in range(a2) if model[pos[c][j]]} for c in cells}
    for c in cells:
        assert len(supp[c]) >= 1
    for idx in range(len(cells) - 1):
        c1, c2 = cells[idx], cells[idx + 1]
        assert supp[c2].issubset(supp[c1])
        if c1[0] != c2[0] and limit_mode == "eq_trunc":
            assert supp[c2] == supp[c1]
        else:
            assert supp[c2] != supp[c1]
    if not uncut:
        for c in cells:
            m, n = c
            S = supp[c]
            if is_atomic_cell(m, n):
                for i0 in range(a0):
                    b0_atoms = set(range(i0 * r1 * r2, (i0 + 1) * r1 * r2))
                    if b0_atoms & S:
                        ok = False
                        for i1 in range(i0 * r1, (i0 + 1) * r1):
                            b1_atoms = set(range(i1 * r2, (i1 + 1) * r2))
                            if len(b1_atoms & S) == 1:
                                ok = True
                                break
                        assert ok, f"Atomic failed at {c}, i0={i0}"
            else:
                for i0 in range(a0):
                    b0_atoms = set(range(i0 * r1 * r2, (i0 + 1) * r1 * r2))
                    if b0_atoms & S:
                        pos_b1 = [
                            i1 for i1 in range(i0 * r1, (i0 + 1) * r1)
                            if set(range(i1 * r2, (i1 + 1) * r2)) & S
                        ]
                        assert len(pos_b1) >= 2, f"Atomless B0->B1 failed at {c}, i0={i0}"
                if strong_atomless:
                    for i1 in range(a1):
                        b1_atoms = set(range(i1 * r2, (i1 + 1) * r2))
                        assert len(b1_atoms & S) != 1, f"Strong atomless failed at {c}, i1={i1}"

    return True, {
        "supp_sizes": {c: len(supp[c]) for c in cells},
        "supp": {c: sorted(supp[c]) for c in cells},
        "vars": s.num_vars,
        "clauses": len(s.clauses),
    }


def solve_abstraction_2_pointclasses(
    x_size=14,
    m_vals=(1, 2),
    n_vals=(0, 1, 2, 3),
    parity_mode="n_mod_2",    # "n_mod_2" | "m_plus_n_n_ge_1" | "m_plus_n_all"
    exact_ba_jump=False,      # Delta^{m+1}_0 = exact BA generated by Sigma^m_{n_max}
    verify_direct_subsets=False,  # For small x_size <= 6, also check all 2^|X| subsets directly
):
    r"""
    Exact Birkhoff-duality encoding of the 2D Sigma^m_n / Pi^m_n / Delta^m_n
    distributive-lattice hierarchy on P(X) with EXACT Separation & Reduction axioms.

    By Birkhoff's Representation Theorem for finite distributive lattices:
      - A sublattice Sigma <= P(X) containing empty, X corresponds BIJECTIVELY to a
        preorder pre[x][y] on X (A in Sigma <-> A is upward-closed under pre).
      - Pi = {X \ A : A in Sigma} = downward-closed sets under pre.
      - Delta = Sigma cap Pi = unions of connected components of the undirected graph of pre.
      - Sigma = Pi (self-dual) <-> pre is symmetric (an equivalence relation).
      - Sigma_1 cup Pi_1 <= Delta_2 <-> (pre_2(x, y) -> pre_1(x, y) & pre_1(y, x)).
      - Red(Pi)  <-> every upset of SCCs is a chain (no x with incomparable a, b above x:
                     pre(x,a) & pre(x,b) -> pre(a,b) | pre(b,a)).
                     Note: Red(Pi) implies Sep(Sigma) (unique top SCC per component).
      - Red(Sigma) <-> every downset of SCCs is a chain (no x with incomparable a, b below x:
                     pre(a,x) & pre(b,x) -> pre(a,b) | pre(b,a)).
                     Note: Red(Sigma) implies Sep(Pi) (unique bottom SCC per component).
      - ~Sep(Pi)   <-> exists a, b in same connected component that are in distinct minimal SCCs
                       (specifically: exists a, b, top with pre(a,top), pre(b,top),
                       and a, b are minimal-like / no c below both a and b — in fact,
                       two disjoint nonempty downsets A, B in the same component!).
                       Simpler & EXACT: under Red(Pi), ~Sep(Pi) <-> exists a, b, t with
                       pre(a, t), pre(b, t), ~pre(a, b), ~pre(b, a) (since their downsets
                       don't overlap! Wait: check if downsets of a, b could overlap at c below both!
                       For Red(Pi), if c <= a and c <= b, then a, b are both above c, forcing
                       pre(a, b) or pre(b, a)!! So under Red(Pi), downsets of incomparable a, b
                       are AUTOMATICALLY DISJOINT!!).
      - Symmetrically, under Red(Sigma), ~Sep(Sigma) <-> exists a, b, bot with
                       pre(bot, a), pre(bot, b), ~pre(a, b), ~pre(b, a)!
    """
    s = CDCLSolver()
    cells = [(m, n) for m in m_vals for n in n_vals]
    X = range(x_size)

    # pre[c][x][y] means x <=_{Sigma_c} y
    pre = {c: [[s.new_var() for _ in X] for _ in X] for c in cells}

    for c in cells:
        m, n = c
        # --- Group: Preorder_Lattice (reflexive + transitive) ---
        for x in X:
            s.add_clause([pre[c][x][x]], group="Preorder_Lattice")
            for y in X:
                if y == x:
                    continue
                for z in X:
                    if z == x or z == y:
                        continue
                    s.add_clause([-pre[c][x][y], -pre[c][y][z], pre[c][x][z]],
                                 group="Preorder_Lattice")

        if n == 0:
            # --- Group: SelfDual_n0 (Sigma^m_0 = Pi^m_0 <=> pre symmetric) ---
            for x in X:
                for y in range(x + 1, x_size):
                    s.add_equiv(pre[c][x][y], pre[c][y][x], group=f"SelfDual_{m}_0")
        else:
            # --- Group: NonSelfDual (exists x, y with pre(x,y) & ~pre(y,x)) ---
            asym = []
            for x in X:
                for y in X:
                    if x == y:
                        continue
                    d = s.new_var()
                    s.add_and_def(d, [pre[c][x][y], -pre[c][y][x]], group=f"NonSelfDual_{m}_{n}")
                    asym.append(d)
            s.add_clause(asym, group=f"NonSelfDual_{m}_{n}")

    # --- Group: Pointclass_Hierarchy (Sigma_c1 cup Pi_c1 <= Delta_c2) ---
    # Exact condition: pre_{c2}(x, y) -> pre_{c1}(x, y) & pre_{c1}(y, x)
    for idx in range(len(cells) - 1):
        c1, c2 = cells[idx], cells[idx + 1]
        for x in X:
            for y in X:
                if x == y:
                    continue
                s.add_clause([-pre[c2][x][y], pre[c1][x][y]], group="Pointclass_Hierarchy")
                s.add_clause([-pre[c2][x][y], pre[c1][y][x]], group="Pointclass_Hierarchy")
        if exact_ba_jump and c1[0] != c2[0]:
            # Delta^{m+1}_0 equals exact BA generated by Sigma^m_{n_max}:
            # pre_{c2}(x, y) <-> pre_{c1}(x, y) & pre_{c1}(y, x)
            for x in X:
                for y in X:
                    if x == y:
                        continue
                    s.add_clause([-pre[c1][x][y], -pre[c1][y][x], pre[c2][x][y]],
                                 group="Exact_BA_Jump")

    # Encode exact Red(Pi), Red(Sigma), ~Sep(Pi), ~Sep(Sigma) in Birkhoff coordinates
    def encode_red_pi(c, grp):
        # Every upset of SCCs is a chain: pre(x,a) & pre(x,b) -> pre(a,b) | pre(b,a)
        for x in X:
            for a in X:
                if a == x:
                    continue
                for b in range(a + 1, x_size):
                    if b == x:
                        continue
                    s.add_clause([-pre[c][x][a], -pre[c][x][b], pre[c][a][b], pre[c][b][a]],
                                 group=grp)

    def encode_red_sigma(c, grp):
        # Every downset of SCCs is a chain: pre(a,x) & pre(b,x) -> pre(a,b) | pre(b,a)
        for x in X:
            for a in X:
                if a == x:
                    continue
                for b in range(a + 1, x_size):
                    if b == x:
                        continue
                    s.add_clause([-pre[c][a][x], -pre[c][b][x], pre[c][a][b], pre[c][b][a]],
                                 group=grp)

    def encode_not_sep_pi(c, grp):
        # Under Red(Pi) (or in general, strong witness): exists a, b, t with
        # pre(a, t), pre(b, t), ~pre(a, b), ~pre(b, a) AND down(a) cap down(b) == empty
        wits = []
        for a in X:
            for b in range(a + 1, x_size):
                # disjoint_down: for all z, not(pre(z,a) & pre(z,b))
                # common_top: exists t with pre(a,t) & pre(b,t)
                for t in X:
                    if t == a or t == b:
                        continue
                    w = s.new_var()
                    lits = [pre[c][a][t], pre[c][b][t], -pre[c][a][b], -pre[c][b][a]]
                    s.add_and_def(w, lits, group=grp)
                    # Also forbid any common lower bound z (guarantees down(a) cap down(b) = empty)
                    for z in X:
                        s.add_clause([-w, -pre[c][z][a], -pre[c][z][b]], group=grp)
                    wits.append(w)
        s.add_clause(wits, group=grp)

    def encode_not_sep_sigma(c, grp):
        # Exists a, b, bot with pre(bot, a), pre(bot, b), ~pre(a, b), ~pre(b, a)
        # AND up(a) cap up(b) == empty
        wits = []
        for a in X:
            for b in range(a + 1, x_size):
                for bot in X:
                    if bot == a or bot == b:
                        continue
                    w = s.new_var()
                    lits = [pre[c][bot][a], pre[c][bot][b], -pre[c][a][b], -pre[c][b][a]]
                    s.add_and_def(w, lits, group=grp)
                    for z in X:
                        s.add_clause([-w, -pre[c][a][z], -pre[c][b][z]], group=grp)
                    wits.append(w)
        s.add_clause(wits, group=grp)

    for c in cells:
        m, n = c
        if parity_mode == "n_mod_2":
            if n == 0:
                continue
            if n % 2 == 1:
                encode_red_pi(c, f"Red_Pi_{m}_{n}")
                encode_not_sep_pi(c, f"NotSep_Pi_{m}_{n}")
            else:
                encode_red_sigma(c, f"Red_Sigma_{m}_{n}")
                encode_not_sep_sigma(c, f"NotSep_Sigma_{m}_{n}")
        elif parity_mode == "m_plus_n_n_ge_1":
            if n == 0:
                continue
            if (m + n) % 2 == 0:
                encode_red_pi(c, f"Red_Pi_{m}_{n}")
                encode_not_sep_pi(c, f"NotSep_Pi_{m}_{n}")
            else:
                encode_red_sigma(c, f"Red_Sigma_{m}_{n}")
                encode_not_sep_sigma(c, f"NotSep_Sigma_{m}_{n}")
        elif parity_mode == "m_plus_n_all":
            if (m, n) == (1, 0):
                continue
            if (m + n) % 2 == 0:
                encode_red_pi(c, f"Red_Pi_{m}_{n}")
                encode_not_sep_pi(c, f"NotSep_Pi_{m}_{n}")
            else:
                encode_red_sigma(c, f"Red_Sigma_{m}_{n}")
                encode_not_sep_sigma(c, f"NotSep_Sigma_{m}_{n}")

    groups = sorted(s.groups.keys())
    model = s.solve(groups)
    if model is None:
        mus, _ = s.find_mus(groups)
        return False, {"mus": mus, "vars": s.num_vars, "clauses": len(s.clauses)}

    # Independent ground-truth semantic verification!
    # Reconstruct preorders, SCCs, connected components, and verify ALL axioms!
    pres = {c: {(x, y) for x in X for y in X if model[pre[c][x][y]]} for c in cells}

    def get_components(R):
        # Connected components of undirected graph of R
        adj = {x: set() for x in X}
        for x, y in R:
            adj[x].add(y)
            adj[y].add(x)
        seen = set()
        comps = []
        for x in X:
            if x not in seen:
                comp = set()
                stack = [x]
                while stack:
                    cur = stack.pop()
                    if cur not in comp:
                        comp.add(cur)
                        stack.extend(adj[cur] - comp)
                seen |= comp
                comps.append(frozenset(comp))
        return comps

    def get_sccs(R):
        seen = set()
        sccs = []
        for x in X:
            if x not in seen:
                scc = frozenset(y for y in X if (x, y) in R and (y, x) in R)
                seen |= scc
                sccs.append(scc)
        return sccs

    summary = {}
    for c in cells:
        R = pres[c]
        for x in X:
            assert (x, x) in R
            for y in X:
                for z in X:
                    if (x, y) in R and (y, z) in R:
                        assert (x, z) in R
        comps = get_components(R)
        sccs = get_sccs(R)
        summary[c] = (len(sccs), len(comps))
        if c[1] == 0:
            assert all((y, x) in R for (x, y) in R)
        else:
            assert any((y, x) not in R for (x, y) in R)

    for idx in range(len(cells) - 1):
        c1, c2 = cells[idx], cells[idx + 1]
        for x, y in pres[c2]:
            assert (x, y) in pres[c1] and (y, x) in pres[c1]
        if exact_ba_jump and c1[0] != c2[0]:
            for x in X:
                for y in X:
                    assert ((x, y) in pres[c2]) == ((x, y) in pres[c1] and (y, x) in pres[c1])

    # Check exact Red & Sep & ~Sep directly (and via 2^|X| subsets if x_size <= 7)
    for c in cells:
        m, n = c
        if n == 0 and parity_mode != "m_plus_n_all":
            continue
        if (m, n) == (1, 0):
            continue
        R = pres[c]
        pi_red_side = ((n % 2 == 1) if parity_mode == "n_mod_2" else ((m + n) % 2 == 0))
        if pi_red_side:
            # Verify Red(Pi): every upset is a chain of SCCs
            for x in X:
                for a in X:
                    for b in X:
                        if (x, a) in R and (x, b) in R:
                            assert (a, b) in R or (b, a) in R
            # Verify Sep(Sigma): every component has a unique top SCC
            for comp in get_components(R):
                assert any(all((y, t) in R for y in comp) for t in comp)
            # Verify ~Sep(Pi): exists component with 2 disjoint downsets
            assert any(
                (a, t) in R and (b, t) in R and (a, b) not in R and (b, a) not in R
                and not any((z, a) in R and (z, b) in R for z in X)
                for a in X for b in X for t in X
            )
        else:
            # Verify Red(Sigma): every downset is a chain of SCCs
            for x in X:
                for a in X:
                    for b in X:
                        if (a, x) in R and (b, x) in R:
                            assert (a, b) in R or (b, a) in R
            # Verify Sep(Pi): every component has a unique bottom SCC
            for comp in get_components(R):
                assert any(all((b, y) in R for y in comp) for b in comp)
            # Verify ~Sep(Sigma): exists component with 2 disjoint upsets
            assert any(
                (bot, a) in R and (bot, b) in R and (a, b) not in R and (b, a) not in R
                and not any((a, z) in R and (b, z) in R for z in X)
                for a in X for b in X for bot in X
            )

    if verify_direct_subsets and x_size <= 8:
        # Exhaustive 2^|X| subset cross-check of lattice closure, hierarchy, Sep, Red!
        full = (1 << x_size) - 1
        sig_fams = {}
        for c in cells:
            R = pres[c]
            S = set()
            for mask in range(1 << x_size):
                if all(not ((mask >> x) & 1) or ((mask >> y) & 1) for x, y in R):
                    S.add(mask)
            P = {full ^ a for a in S}
            D = S & P
            sig_fams[c] = (S, P, D)
            assert 0 in S and full in S
            for a in S:
                for b in S:
                    assert (a | b) in S and (a & b) in S
            m, n = c
            if n == 0 and parity_mode != "m_plus_n_all":
                assert S == P
                continue
            if (m, n) == (1, 0):
                assert S == P
                continue
            pi_red_side = ((n % 2 == 1) if parity_mode == "n_mod_2" else ((m + n) % 2 == 0))
            def chk_sep(G, D_):
                return all(any((d & a) == a and (d & b) == 0 for d in D_)
                           for a in G for b in G if (a & b) == 0)
            def chk_red(G):
                return all(any((ap & bp) == 0 and (ap | bp) == (a | b)
                               and (ap & a) == ap and (bp & b) == bp
                               for ap in G for bp in G)
                           for a in G for b in G)
            if pi_red_side:
                assert chk_red(P) and chk_sep(S, D) and not chk_sep(P, D)
            else:
                assert chk_red(S) and chk_sep(P, D) and not chk_sep(S, D)
        for idx in range(len(cells) - 1):
            c1, c2 = cells[idx], cells[idx + 1]
            assert (sig_fams[c1][0] | sig_fams[c1][1]).issubset(sig_fams[c2][2])

    return True, {
        "scc_comp": summary,
        "vars": s.num_vars,
        "clauses": len(s.clauses),
    }


def solve_abstraction_2_coupled(
    m_vals=(1, 2),
    n_vals=(0, 1, 2),
    a0=1, r1=6, r2=2,
    parity_mode="n_mod_2",       # "n_mod_2" | "m_plus_n_n_ge_1"
    same_level_split=False,      # If True, demand splits/atoms lie in Delta^m_n (vs Delta^m_{n+1})
):
    """
    Coupled 2D Ideal Grid (I^m_n on B0 c B1 c B2 = P(X)) + Pointclass Grid
    (Sigma^m_n via Birkhoff preorders on the SAME X):
      - B0-atoms are in Delta^1_0.
      - Every atomic witness C (B1-atom with |C cap S(I^m_n)| == 1) is definable in
        Delta_{next} (or Delta_c if same_level_split).
      - Every atomless split of A in B0 uses two B1-atoms definable in Delta_{next}
        (or Delta_c if same_level_split).
    """
    s = CDCLSolver()
    cells = [(m, n) for m in m_vals for n in n_vals]
    a1 = a0 * r1
    a2 = a1 * r2
    X = range(a2)

    pos = {c: [s.new_var() for _ in X] for c in cells}
    pre = {c: [[s.new_var() for _ in X] for _ in X] for c in cells}

    # Ideal axioms
    for c in cells:
        s.add_clause(pos[c], group="Proper_Ideal")
    for idx in range(len(cells) - 1):
        c1, c2 = cells[idx], cells[idx + 1]
        diffs = []
        for j in X:
            s.add_clause([-pos[c2][j], pos[c1][j]], group="Ideal_Monotone")
            d = s.new_var()
            s.add_and_def(d, [pos[c1][j], -pos[c2][j]], group="Ideal_Strict")
            diffs.append(d)
        s.add_clause(diffs, group="Ideal_Strict")

    # Pointclass preorder axioms
    for c in cells:
        m, n = c
        for x in X:
            s.add_clause([pre[c][x][x]], group="Preorder_Lattice")
            for y in X:
                if y == x:
                    continue
                for z in X:
                    if z == x or z == y:
                        continue
                    s.add_clause([-pre[c][x][y], -pre[c][y][z], pre[c][x][z]],
                                 group="Preorder_Lattice")
        if n == 0:
            for x in X:
                for y in range(x + 1, a2):
                    s.add_equiv(pre[c][x][y], pre[c][y][x], group=f"SelfDual_{m}_0")
        else:
            asym = []
            for x in X:
                for y in X:
                    if x != y:
                        d = s.new_var()
                        s.add_and_def(d, [pre[c][x][y], -pre[c][y][x]], group=f"NonSelfDual_{m}_{n}")
                        asym.append(d)
            s.add_clause(asym, group=f"NonSelfDual_{m}_{n}")

    for idx in range(len(cells) - 1):
        c1, c2 = cells[idx], cells[idx + 1]
        for x in X:
            for y in X:
                if x != y:
                    s.add_clause([-pre[c2][x][y], pre[c1][x][y]], group="PC_Hierarchy")
                    s.add_clause([-pre[c2][x][y], pre[c1][y][x]], group="PC_Hierarchy")

    # Red / ~Sep on n >= 1
    for c in cells:
        m, n = c
        if n == 0:
            continue
        pi_red = ((n % 2 == 1) if parity_mode == "n_mod_2" else ((m + n) % 2 == 0))
        if pi_red:
            for x in X:
                for a in X:
                    if a == x:
                        continue
                    for b in range(a + 1, a2):
                        if b == x:
                            continue
                        s.add_clause([-pre[c][x][a], -pre[c][x][b], pre[c][a][b], pre[c][b][a]],
                                     group=f"Red_Pi_{m}_{n}")
            wits = []
            for a in X:
                for b in range(a + 1, a2):
                    for t in X:
                        if t == a or t == b:
                            continue
                        w = s.new_var()
                        s.add_and_def(w, [pre[c][a][t], pre[c][b][t], -pre[c][a][b], -pre[c][b][a]],
                                      group=f"NotSep_Pi_{m}_{n}")
                        for z in X:
                            s.add_clause([-w, -pre[c][z][a], -pre[c][z][b]],
                                         group=f"NotSep_Pi_{m}_{n}")
                        wits.append(w)
            s.add_clause(wits, group=f"NotSep_Pi_{m}_{n}")
        else:
            for x in X:
                for a in X:
                    if a == x:
                        continue
                    for b in range(a + 1, a2):
                        if b == x:
                            continue
                        s.add_clause([-pre[c][a][x], -pre[c][b][x], pre[c][a][b], pre[c][b][a]],
                                     group=f"Red_Sigma_{m}_{n}")
            wits = []
            for a in X:
                for b in range(a + 1, a2):
                    for bot in X:
                        if bot == a or bot == b:
                            continue
                        w = s.new_var()
                        s.add_and_def(w, [pre[c][bot][a], pre[c][bot][b], -pre[c][a][b], -pre[c][b][a]],
                                      group=f"NotSep_Sigma_{m}_{n}")
                        for z in X:
                            s.add_clause([-w, -pre[c][a][z], -pre[c][b][z]],
                                         group=f"NotSep_Sigma_{m}_{n}")
                        wits.append(w)
            s.add_clause(wits, group=f"NotSep_Sigma_{m}_{n}")

    # B1-atom definability in Delta_c: b1_in_delta[c][i1] <-> no pre[c] edge crosses boundary of B1-atom i1
    b1_in_delta = {c: [s.new_var() for _ in range(a1)] for c in cells}
    b1_pos = {c: [s.new_var() for _ in range(a1)] for c in cells}
    b1_is_atom = {c: [s.new_var() for _ in range(a1)] for c in cells}
    b0_pos = {c: [s.new_var() for _ in range(a0)] for c in cells}
    for c in cells:
        for i1 in range(a1):
            inside = list(range(i1 * r2, (i1 + 1) * r2))
            outside = [x for x in X if x not in inside]
            no_cross = []
            for x in inside:
                for y in outside:
                    no_cross.append(-pre[c][x][y])
                    no_cross.append(-pre[c][y][x])
            s.add_and_def(b1_in_delta[c][i1], no_cross, group="Aux_Defs")

            sub = [pos[c][x] for x in inside]
            s.add_or_def(b1_pos[c][i1], sub, group="Aux_Defs")
            one_cases = []
            for k in range(r2):
                w = s.new_var()
                s.add_and_def(w, [sub[k]] + [-sub[t] for t in range(r2) if t != k], group="Aux_Defs")
                one_cases.append(w)
            s.add_or_def(b1_is_atom[c][i1], one_cases, group="Aux_Defs")
        for i0 in range(a0):
            s.add_or_def(b0_pos[c][i0], b1_pos[c][i0 * r1:(i0 + 1) * r1], group="Aux_Defs")

    # Coupled Ideal Atomicity/Atomlessness with Delta-definable witnesses
    for idx, c in enumerate(cells):
        m, n = c
        atomic = ((n % 2 == 0) if parity_mode == "n_mod_2" else ((m + n + 1) % 2 == 0))
        def_c = c if (same_level_split or idx == len(cells) - 1) else cells[idx + 1]
        if atomic:
            for i0 in range(a0):
                wits = []
                for i1 in range(i0 * r1, (i0 + 1) * r1):
                    w = s.new_var()
                    s.add_and_def(w, [b1_is_atom[c][i1], b1_in_delta[def_c][i1]],
                                  group=f"Coupled_Atomic_{m}_{n}")
                    wits.append(w)
                s.add_clause([-b0_pos[c][i0]] + wits, group=f"Coupled_Atomic_{m}_{n}")
        else:
            for i0 in range(a0):
                # Exists two distinct B1-atoms in i0 that are both I-pos and Delta-definable
                pair_wits = []
                for i1, i2 in combinations(range(i0 * r1, (i0 + 1) * r1), 2):
                    w = s.new_var()
                    s.add_and_def(w, [b1_pos[c][i1], b1_pos[c][i2],
                                      b1_in_delta[def_c][i1], b1_in_delta[def_c][i2]],
                                  group=f"Coupled_Atomless_{m}_{n}")
                    pair_wits.append(w)
                s.add_clause([-b0_pos[c][i0]] + pair_wits, group=f"Coupled_Atomless_{m}_{n}")
            for i1 in range(a1):
                s.add_clause([-b1_is_atom[c][i1]], group=f"Coupled_Atomless_{m}_{n}")

    groups = sorted(s.groups.keys())
    model = s.solve(groups)
    if model is None:
        mus, _ = s.find_mus(groups)
        return False, {"mus": mus, "vars": s.num_vars, "clauses": len(s.clauses)}

    # Independent semantic verification of coupled model!
    supp = {c: {x for x in X if model[pos[c][x]]} for c in cells}
    pres = {c: {(x, y) for x in X for y in X if model[pre[c][x][y]]} for c in cells}
    for idx, c in enumerate(cells):
        m, n = c
        assert len(supp[c]) >= 1
        if idx + 1 < len(cells):
            assert supp[cells[idx + 1]] < supp[c]
            for x, y in pres[cells[idx + 1]]:
                assert (x, y) in pres[c] and (y, x) in pres[c]
        def_c = c if (same_level_split or idx == len(cells) - 1) else cells[idx + 1]
        def is_delta(i1):
            ins = set(range(i1 * r2, (i1 + 1) * r2))
            return all((x in ins) == (y in ins) for (x, y) in pres[def_c])
        atomic = ((n % 2 == 0) if parity_mode == "n_mod_2" else ((m + n + 1) % 2 == 0))
        if atomic:
            assert any(len(set(range(i1 * r2, (i1 + 1) * r2)) & supp[c]) == 1 and is_delta(i1)
                       for i1 in range(a1))
        else:
            assert all(len(set(range(i1 * r2, (i1 + 1) * r2)) & supp[c]) != 1 for i1 in range(a1))
            good = [i1 for i1 in range(a1)
                    if (set(range(i1 * r2, (i1 + 1) * r2)) & supp[c]) and is_delta(i1)]
            assert len(good) >= 2
    return True, {
        "supp_sizes": {c: len(supp[c]) for c in cells},
        "vars": s.num_vars,
        "clauses": len(s.clauses),
    }


# =============================================================================
# 3. ABSTRACTION 3: WELL-ORDERABLE beta_kappa + FILTER-EXT + ANTI-COVERING
# =============================================================================

def solve_abstraction_3(
    rho=4,          # |R_0|
    k=3,            # Covers are subsets of R_0 of size < k (i.e. <= k-1)
    u0=4, u1=6,     # Layered well-orderable ultrafilter space U_0 c U_1 (well-ordered by index!)
    d_dir=2,        # d-directedness (2-directed)
    u_directed=True,# U_0 -> U_1 is d-directed under Ketonen/RK preorder le_u
    phi_covering=True,
    phi_monotone=False,  # u <=_U w -> Phi(u) <= Phi(w)
    phi_antitone=False,  # u <=_U w -> Phi(w) <= Phi(u)
    anti_covering=True,  # Layered Anti-Covering on B0 = Phi(U0) <= B1 = Phi(U1)
    cosmall_filter_ext=False, # Co-small c=2 filter extends to some u in U_0
    phi_in_u=False,           # Require concentration Phi(u) in u for u in U_0
):
    """
    Layered zf-readback abstraction of well-orderable beta_kappa (U_0 c U_1)
    + Filter-Extension + definable map Phi: U_1 -> [R_0]^{<k} vs. Anti-Covering.
    """
    s = CDCLSolver()
    # Enumerate all legal small covers [R_0]^{<k} (nonempty or arbitrary subsets of size < k)
    covers = []
    for sz in range(k):
        for comb in combinations(range(rho), sz):
            covers.append(frozenset(comb))
    num_cov = len(covers)
    cov_idx = {c: i for i, c in enumerate(covers)}

    # Phi[u][ci] means Phi(u) = covers[ci]
    phi = [[s.new_var() for _ in range(num_cov)] for _ in range(u1)]
    for u in range(u1):
        s.add_exactly_one(phi[u], group="Phi_Func")

    # Preorder le[u][w] on U_1 (representing <=_k or <=_RK on ultrafilters)
    le = [[s.new_var() for _ in range(u1)] for _ in range(u1)]
    for u in range(u1):
        s.add_clause([le[u][u]], group="U_Preorder")
    for u in range(u1):
        for v in range(u1):
            for w in range(u1):
                if len({u, v, w}) == 3:
                    s.add_clause([-le[u][v], -le[v][w], le[u][w]], group="U_Preorder")

    # --- Group: U_Directed (layered d-directedness: for all u_1..u_d in U_0,
    #     exists w in U_1 above all of them in le) ---
    if u_directed:
        for tup in combinations(range(u0), d_dir):
            wits = []
            for w in range(u1):
                z = s.new_var()
                s.add_and_def(z, [le[u][w] for u in tup], group="U_Directed")
                wits.append(z)
            s.add_clause(wits, group="U_Directed")

    # --- Group: Phi_Covering (Union_{u in U_0} Phi(u) = R_0) ---
    if phi_covering:
        for x in range(rho):
            opts = [phi[u][ci] for u in range(u0) for ci in range(num_cov) if x in covers[ci]]
            s.add_clause(opts, group="Phi_Covering")

    # --- Group: Phi_Monotone (le[u][w] -> Phi(u) <= Phi(w)) ---
    if phi_monotone:
        for u in range(u1):
            for w in range(u1):
                if u == w:
                    continue
                for ci in range(num_cov):
                    for cj in range(num_cov):
                        if not covers[ci].issubset(covers[cj]):
                            s.add_clause([-le[u][w], -phi[u][ci], -phi[w][cj]],
                                         group="Phi_Monotone")

    # --- Group: Phi_Antitone (le[u][w] -> Phi(w) <= Phi(u)) ---
    if phi_antitone:
        for u in range(u1):
            for w in range(u1):
                if u == w:
                    continue
                for ci in range(num_cov):
                    for cj in range(num_cov):
                        if not covers[cj].issubset(covers[ci]):
                            s.add_clause([-le[u][w], -phi[u][ci], -phi[w][cj]],
                                         group="Phi_Antitone")

    # --- Group: Anti_Covering on B0 = Phi(U0) <= B1 = Phi(U1) ---
    # Forbids BOTH Covering(B0) AND Layered d-Directedness(B0 -> B1).
    # Specifically: either NOT Covering(B0), OR exists a d-tuple of sets in B0
    # whose union is NOT contained in ANY set of B1!
    if anti_covering:
        # in_b0[ci] <-> OR_{u in U0} phi[u][ci]
        # in_b1[ci] <-> OR_{u in U1} phi[u][ci]
        in_b0 = [s.new_var() for _ in range(num_cov)]
        in_b1 = [s.new_var() for _ in range(num_cov)]
        for ci in range(num_cov):
            s.add_or_def(in_b0[ci], [phi[u][ci] for u in range(u0)], group="Aux_Defs")
            s.add_or_def(in_b1[ci], [phi[u][ci] for u in range(u1)], group="Aux_Defs")

        # Anti-covering witness: either some x in R_0 is uncovered by B0,
        # OR there exist ci1..cid in B0 such that NO cj in B1 covers union(ci1..cid).
        escape_wits = []
        # Option 1: some x uncovered
        for x in range(rho):
            w = s.new_var()
            cov_x = [in_b0[ci] for ci in range(num_cov) if x in covers[ci]]
            s.add_and_def(w, [-l for l in cov_x], group="Anti_Covering")
            escape_wits.append(w)
        # Option 2: some d-tuple in B0 fails to have an upper bound in B1
        for tup in combinations(range(num_cov), d_dir):
            uni = frozenset().union(*(covers[ci] for ci in tup))
            supers = [in_b1[cj] for cj in range(num_cov) if uni.issubset(covers[cj])]
            w = s.new_var()
            s.add_and_def(w, [in_b0[ci] for ci in tup] + [-l for l in supers],
                          group="Anti_Covering")
            escape_wits.append(w)
        s.add_clause(escape_wits, group="Anti_Covering")

    # --- Optional Group: Co-Small c=2 Filter-Extension + Concentration Phi(u) in u ---
    # Each u in U1 decides every set c in [R_0]^{<k} (mem[u][ci] means covers[ci] in u,
    # complement R_0 \ covers[ci] is in u iff not mem[u][ci]).
    # Consistency: if c1, c2 in u then c1 cap c2 != empty; if c1 in u and c2^c in u then c1 \ c2 != empty;
    # if c1^c, c2^c in u then c1 cup c2 != R_0 (2-IP on co-small sets!).
    mem = None
    if cosmall_filter_ext or phi_in_u:
        mem = [[s.new_var() for _ in range(num_cov)] for _ in range(u1)]
        for u in range(u1):
            # Empty set not in u
            s.add_clause([-mem[u][cov_idx[frozenset()]]], group="UF_Consistent")
            for ci in range(num_cov):
                for cj in range(ci, num_cov):
                    c1, c2 = covers[ci], covers[cj]
                    if len(c1 & c2) == 0:
                        s.add_clause([-mem[u][ci], -mem[u][cj]], group="UF_Consistent")
                    if c1.issubset(c2):
                        s.add_clause([-mem[u][ci], mem[u][cj]], group="UF_Consistent")
                    if len(c1 | c2) == rho:
                        s.add_clause([mem[u][ci], mem[u][cj]], group="UF_Consistent")

        # Co-small filter F = {R_0 \ c : c in [R_0]^{<k}} has 2-IP iff 2*(k-1) < rho!
        if cosmall_filter_ext and 2 * (k - 1) < rho:
            ext_opts = []
            for u in range(u0):
                w = s.new_var()
                s.add_and_def(w, [-mem[u][ci] for ci in range(num_cov)],
                              group="CoSmall_FilterExt")
                ext_opts.append(w)
            s.add_clause(ext_opts, group="CoSmall_FilterExt")

        # Concentration: for every u in U0, Phi(u) in u
        if phi_in_u:
            for u in range(u0):
                for ci in range(num_cov):
                    s.add_clause([-phi[u][ci], mem[u][ci]], group="Phi_In_U")

    groups = sorted(s.groups.keys())
    model = s.solve(groups)
    if model is None:
        mus, _ = s.find_mus(groups)
        return False, {"mus": mus, "vars": s.num_vars, "clauses": len(s.clauses)}

    # Independent ground-truth semantic verification!
    phi_map = {}
    for u in range(u1):
        hits = [ci for ci in range(num_cov) if model[phi[u][ci]]]
        assert len(hits) == 1
        phi_map[u] = covers[hits[0]]
    le_rel = {(u, w) for u in range(u1) for w in range(u1) if model[le[u][w]]}
    for u in range(u1):
        assert (u, u) in le_rel
    for u in range(u1):
        for v in range(u1):
            for w in range(u1):
                if (u, v) in le_rel and (v, w) in le_rel:
                    assert (u, w) in le_rel
    if u_directed:
        for tup in combinations(range(u0), d_dir):
            assert any(all((u, w) in le_rel for u in tup) for w in range(u1))
    b0 = {phi_map[u] for u in range(u0)}
    b1 = {phi_map[u] for u in range(u1)}
    if phi_covering:
        assert set().union(*b0) == set(range(rho))
    if phi_monotone:
        for u, w in le_rel:
            assert phi_map[u].issubset(phi_map[w])
    if phi_antitone:
        for u, w in le_rel:
            assert phi_map[w].issubset(phi_map[u])
    if anti_covering:
        covered = (set().union(*b0) == set(range(rho)))
        directed = all(any((c1 | c2).issubset(c3) for c3 in b1)
                       for c1, c2 in combinations(b0, 2))
        assert not (covered and directed), "Anti-covering violated!"
    if cosmall_filter_ext and 2 * (k - 1) < rho:
        assert any(all(not model[mem[u][ci]] for ci in range(num_cov)) for u in range(u0))
    if phi_in_u:
        for u in range(u0):
            assert model[mem[u][cov_idx[phi_map[u]]]]

    return True, {
        "phi": {u: sorted(phi_map[u]) for u in range(u1)},
        "le_edges": [(u, w) for u, w in sorted(le_rel) if u != w],
        "b0": [sorted(c) for c in sorted(b0, key=lambda x: (len(x), sorted(x)))],
        "b1": [sorted(c) for c in sorted(b1, key=lambda x: (len(x), sorted(x)))],
        "vars": s.num_vars,
        "clauses": len(s.clauses),
    }


# =============================================================================
# MAIN DRIVER
# =============================================================================

def main():
    t0 = time.time()
    sc, uc = verify_solver_self_test()
    print(f"[SELF-TEST] CDCL + MUS vs brute-force (80 random 3-SAT): PASS "
          f"(SAT={sc}, UNSAT={uc}, {time.time()-t0:.2f}s)\n")

    print("=" * 78)
    print("ABSTRACTION 1: ULTRAFILTER SPACE + KETONEN + PURITZ + EMBEDDING ACTION")
    print("=" * 78)
    a1_tests = [
        ("1.1a Uncut total (N=4, E=4, inj, w=2)", dict(
            n0=4, n1=4, num_emb=4, width=2, injective=True, pair_fixing=False, all_movable=False)),
        ("1.1b Uncut non-inj (N=4, E=4, w=2, 1-fix, !all_mov)", dict(
            n0=4, n1=4, num_emb=4, width=2, injective=False, order_reflecting=False,
            pair_fixing=False, all_movable=False)),
        ("1.1c Uncut non-inj + all_mov (N=4, E=4, w=2)", dict(
            n0=4, n1=4, num_emb=4, width=2, injective=False, order_reflecting=False,
            pair_fixing=False, all_movable=True)),
        ("1.2a Layered zf-readback (N0=3,N1=6, E=4, inj, w=1, 1-fix+all_mov)", dict(
            n0=3, n1=6, num_emb=4, width=1, injective=True, pair_fixing=False, all_movable=True)),
        ("1.2b Layered zf-readback (N0=3,N1=6, E=4, inj, w=1, PAIR-fix+all_mov)", dict(
            n0=3, n1=6, num_emb=4, width=1, injective=True, pair_fixing=True, all_movable=True)),
        ("1.2c Layered zf-readback (N0=4,N1=8, E=6, inj, w=2, PAIR-fix+all_mov)", dict(
            n0=4, n1=8, num_emb=6, width=2, injective=True, pair_fixing=True, all_movable=True)),
        ("1.2d Layered zf-readback (N0=5,N1=10, E=10, inj, w=2, PAIR-fix+all_mov)", dict(
            n0=5, n1=10, num_emb=10, width=2, injective=True, pair_fixing=True, all_movable=True)),
        ("1.2e 3-Layer CLOSED-A1 Monoid Artifact (N0=2,N1=4,N2=5, E=3, w=1)", dict(
            n0=2, n1=4, num_emb=3, width=1, injective=True, pair_fixing=False, all_movable=True,
            monoid_n2=5, monoid_mode="closed_A1")),
        ("1.2f 3-Layer zf-readback Monoid (N0=3,N1=6,N2=9, E=4, inj, w=1, PAIR-fix+all_mov)", dict(
            n0=3, n1=6, num_emb=4, width=1, injective=True, pair_fixing=True, all_movable=True,
            monoid_n2=9, monoid_mode="zf_layered")),
        ("1.2f2 3-Layer zf-readback Monoid (N0=4,N1=8,N2=12, E=6, inj, w=2, PAIR-fix+all_mov)", dict(
            n0=4, n1=8, num_emb=6, width=2, injective=True, pair_fixing=True, all_movable=True,
            monoid_n2=12, monoid_mode="zf_layered")),
        ("1.2g Coupled FilterExt(c=2)+Puritz(r=3,B=3) FREE base (N0=3,N1=6, PAIR-fix)", dict(
            n0=3, n1=6, num_emb=4, width=1, injective=True, pair_fixing=True, all_movable=True,
            coupled_filter_ext=True, force_reg_base=False, puritz_B=3)),
        ("1.2g2 Coupled FilterExt+Puritz+Hausdorff+Equivariant e_S (N0=3,N1=6, PAIR-fix)", dict(
            n0=3, n1=6, num_emb=4, width=1, injective=True, pair_fixing=True, all_movable=True,
            coupled_filter_ext=True, force_reg_base=False, equivariant_uf=True, puritz_B=3)),
        ("1.2h Coupled FilterExt(c=2)+Puritz(r=3,B=3) PLANTED reg-base (shadow Lemma 0)", dict(
            n0=3, n1=6, num_emb=4, width=1, injective=True, pair_fixing=True, all_movable=True,
            coupled_filter_ext=True, force_reg_base=True, puritz_B=3)),
        ("1.2i Layered + Successor-Rigid (N0=3,N1=6, E=4, PAIR-fix) [size-3 artifact]", dict(
            n0=3, n1=6, num_emb=4, width=1, injective=True, pair_fixing=True, all_movable=True,
            successor_rigid=True)),
        ("1.2j Layered + Successor-Rigid (N0=4,N1=8, E=6, PAIR-fix)", dict(
            n0=4, n1=8, num_emb=6, width=1, injective=True, pair_fixing=True, all_movable=True,
            successor_rigid=True)),
    ]
    for label, kw in a1_tests:
        ts = time.time()
        ok, info = solve_abstraction_1(**kw)
        dt = time.time() - ts
        if ok:
            print(f"  [SAT  {dt:.3f}s] {label} | vars={info['vars']} cl={info['clauses']}")
            if label.startswith(("1.2b", "1.2f ", "1.2g2", "1.2j")):
                print(f"      lt_sample={info['lt'][:12]}... embs={info['embs'][:4]}")
        else:
            print(f"  [UNSAT {dt:.3f}s] {label} | MUS={info['mus']}")

    print("\n" + "=" * 78)
    print("ABSTRACTION 2: DOUBLE-PARITY PI^m_n IDEAL GRID & POINTCLASS CALCULUS")
    print("=" * 78)
    a2_ideal_tests = [
        ("2.1 Uncut flat P(X) (m=1..3, n=0..3, n_mod_2, a2=16)", dict(
            parity_mode="n_mod_2", limit_mode="strict", uncut=True, a0=2, r1=4, r2=2)),
        ("2.2a Layered B0cB1cB2 (3x4 grid, Rule A: n mod 2, STRICT limit)", dict(
            parity_mode="n_mod_2", limit_mode="strict", a0=2, r1=8, r2=2)),
        ("2.2b Layered B0cB1cB2 (3x4 grid, Rule A: n mod 2, TRUNC eq n_max=3)", dict(
            parity_mode="n_mod_2", limit_mode="eq_trunc", n_vals=(0, 1, 2, 3), a0=2, r1=8, r2=2)),
        ("2.2c Layered B0cB1cB2 (3x3 grid, Rule A: n mod 2, TRUNC eq n_max=2)", dict(
            parity_mode="n_mod_2", limit_mode="eq_trunc", n_vals=(0, 1, 2), a0=2, r1=6, r2=2)),
        ("2.2d Layered B0cB1cB2 (3x4 grid, Rule B: (m+n+1) mod 2, STRICT limit)", dict(
            parity_mode="m_plus_n_plus_1", limit_mode="strict", a0=2, r1=8, r2=2)),
        ("2.2e Layered B0cB1cB2 (3x4 grid, Rule B: (m+n+1) mod 2, TRUNC eq n_max=3)", dict(
            parity_mode="m_plus_n_plus_1", limit_mode="eq_trunc", n_vals=(0, 1, 2, 3), a0=2, r1=8, r2=2)),
        ("2.2f Layered B0cB1cB2 (3x3 grid, Rule B: (m+n+1) mod 2, TRUNC eq n_max=2)", dict(
            parity_mode="m_plus_n_plus_1", limit_mode="eq_trunc", n_vals=(0, 1, 2), a0=2, r1=6, r2=2)),
    ]
    for label, kw in a2_ideal_tests:
        ts = time.time()
        ok, info = solve_abstraction_2_ideals(**kw)
        dt = time.time() - ts
        if ok:
            print(f"  [SAT  {dt:.3f}s] {label} | vars={info['vars']} cl={info['clauses']}")
            if label.startswith(("2.2a", "2.2d")):
                print(f"      |S(I^m_n)|={info['supp_sizes']}")
        else:
            print(f"  [UNSAT {dt:.3f}s] {label} | MUS={info['mus']}")

    a2_pc_tests = [
        ("2.3a Pointclasses (1x4, |X|=7, Rule A: n mod 2, +2^|X| brute check)", dict(
            x_size=7, m_vals=(1,), n_vals=(0, 1, 2, 3), parity_mode="n_mod_2",
            verify_direct_subsets=True)),
        ("2.3b Pointclasses (2x4, |X|=13, Rule A: n mod 2, Exact BA jump)", dict(
            x_size=13, m_vals=(1, 2), n_vals=(0, 1, 2, 3), parity_mode="n_mod_2",
            exact_ba_jump=True)),
        ("2.3c Pointclasses (2x4, |X|=13, Rule B: (m+n) mod 2 for n>=1, Exact BA jump)", dict(
            x_size=13, m_vals=(1, 2), n_vals=(0, 1, 2, 3), parity_mode="m_plus_n_n_ge_1",
            exact_ba_jump=True)),
        ("2.3d Pointclasses (2x2, |X|=5, Rule B NAIVE at (2,0): ~Sep at n=0)", dict(
            x_size=5, m_vals=(1, 2), n_vals=(0, 1), parity_mode="m_plus_n_all",
            exact_ba_jump=True)),
        ("2.3e Pointclasses (3x3, |X|=13, Rule A: n mod 2, Exact BA jump)", dict(
            x_size=13, m_vals=(1, 2, 3), n_vals=(0, 1, 2), parity_mode="n_mod_2",
            exact_ba_jump=True)),
        ("2.3f Pointclasses (3x3, |X|=13, Rule B: (m+n) mod 2 for n>=1, Exact BA jump)", dict(
            x_size=13, m_vals=(1, 2, 3), n_vals=(0, 1, 2), parity_mode="m_plus_n_n_ge_1",
            exact_ba_jump=True)),
    ]
    for label, kw in a2_pc_tests:
        ts = time.time()
        ok, info = solve_abstraction_2_pointclasses(**kw)
        dt = time.time() - ts
        if ok:
            print(f"  [SAT  {dt:.3f}s] {label} | vars={info['vars']} cl={info['clauses']}")
            print(f"      (SCCs,Comps)={info['scc_comp']}")
        else:
            print(f"  [UNSAT {dt:.3f}s] {label} | MUS={info['mus']}")

    a2_coupled_tests = [
        ("2.4a Coupled Ideal+PC (1x3, |X|=10, Rule A: n mod 2, Delta_{next})", dict(
            m_vals=(1,), n_vals=(0, 1, 2), a0=1, r1=5, r2=2,
            parity_mode="n_mod_2", same_level_split=False)),
        ("2.4b Coupled Ideal+PC (2x2, |X|=12, Rule A: n mod 2, Delta_{next})", dict(
            m_vals=(1, 2), n_vals=(0, 1), a0=1, r1=6, r2=2,
            parity_mode="n_mod_2", same_level_split=False)),
        ("2.4c Coupled Ideal+PC (2x2, |X|=10, Rule B: (m+n) flip, Delta_{next})", dict(
            m_vals=(1, 2), n_vals=(0, 1), a0=1, r1=5, r2=2,
            parity_mode="m_plus_n_n_ge_1", same_level_split=False)),
        ("2.4d Coupled Ideal+PC (1x3, |X|=12, Rule A, SAME-LEVEL Delta^m_n)", dict(
            m_vals=(1,), n_vals=(0, 1, 2), a0=1, r1=6, r2=2,
            parity_mode="n_mod_2", same_level_split=True)),
    ]
    for label, kw in a2_coupled_tests:
        ts = time.time()
        ok, info = solve_abstraction_2_coupled(**kw)
        dt = time.time() - ts
        if ok:
            print(f"  [SAT  {dt:.3f}s] {label} | vars={info['vars']} cl={info['clauses']}")
            print(f"      |S(I^m_n)|={info['supp_sizes']}")
        else:
            print(f"  [UNSAT {dt:.3f}s] {label} | MUS={info['mus']}")

    print("\n" + "=" * 78)
    print("ABSTRACTION 3: WELL-ORDERABLE beta_kappa + FILTER-EXT + ANTI-COVERING")
    print("=" * 78)
    a3_tests = [
        ("3.0 Uncut finite vacuity check (rho=3, k=3, U0=U1=4, Monotone, NO AntiCov)", dict(
            rho=3, k=3, u0=4, u1=4, u_directed=True, phi_covering=True,
            phi_monotone=True, anti_covering=False)),
        ("3.1 Baseline (rho=4, k=3, U0=4, U1=6, U_dir + Cover + AntiCov, FREE Phi)", dict(
            rho=4, k=3, u0=4, u1=6, u_directed=True, phi_covering=True,
            phi_monotone=False, anti_covering=True)),
        ("3.2 Larger Baseline (rho=5, k=3, U0=5, U1=7, U_dir + Cover + AntiCov, FREE Phi)", dict(
            rho=5, k=3, u0=5, u1=7, u_directed=True, phi_covering=True,
            phi_monotone=False, anti_covering=True)),
        ("3.3 Antitone Phi (rho=4, k=3, U0=4, U1=6, U_dir + Cover + AntiCov + Antitone)", dict(
            rho=4, k=3, u0=4, u1=6, u_directed=True, phi_covering=True,
            phi_antitone=True, anti_covering=True)),
        ("3.4a Monotone Phi WITHOUT AntiCov (rho=3, k=3, U0=3, U1=6) [buffer check]", dict(
            rho=3, k=3, u0=3, u1=6, u_directed=True, phi_covering=True,
            phi_monotone=True, anti_covering=False)),
        ("3.4b Monotone Phi WITH AntiCov (rho=3, k=3, U0=3, U1=6)", dict(
            rho=3, k=3, u0=3, u1=6, u_directed=True, phi_covering=True,
            phi_monotone=True, anti_covering=True)),
        ("3.5a Monotone Phi WITHOUT AntiCov (rho=4, k=4, U0=3, U1=6) [buffer check]", dict(
            rho=4, k=4, u0=3, u1=6, u_directed=True, phi_covering=True,
            phi_monotone=True, anti_covering=False)),
        ("3.5b Monotone Phi WITH AntiCov (rho=4, k=4, U0=3, U1=6)", dict(
            rho=4, k=4, u0=3, u1=6, u_directed=True, phi_covering=True,
            phi_monotone=True, anti_covering=True)),
        ("3.6 Co-Small FilterExt + Concentration Phi(u) in u (rho=5, k=3, U0=4, U1=5)", dict(
            rho=5, k=3, u0=4, u1=5, u_directed=True, phi_covering=True,
            phi_monotone=False, anti_covering=True, cosmall_filter_ext=True, phi_in_u=True)),
        ("3.7 Co-Small FilterExt WITHOUT Phi(u) in u (rho=5, k=3, U0=4, U1=5, FREE Phi)", dict(
            rho=5, k=3, u0=4, u1=5, u_directed=True, phi_covering=True,
            phi_monotone=False, anti_covering=True, cosmall_filter_ext=True, phi_in_u=False)),
    ]
    for label, kw in a3_tests:
        ts = time.time()
        ok, info = solve_abstraction_3(**kw)
        dt = time.time() - ts
        if ok:
            print(f"  [SAT  {dt:.3f}s] {label} | vars={info['vars']} cl={info['clauses']}")
            if label.startswith(("3.1", "3.3", "3.4a", "3.7")):
                print(f"      B0={info['b0']} B1={info['b1']} le={info['le_edges'][:8]}")
        else:
            print(f"  [UNSAT {dt:.3f}s] {label} | MUS={info['mus']}")

    print(f"\n[DONE] Total elapsed: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
