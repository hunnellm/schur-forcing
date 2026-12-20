#!/usr/bin/env python3
"""Depth-k Schur forcing (Def. 'depth-k Schur forcing' of zhat-schur-paper.tex) by lazy SAT.

Configuration: loop set L (SAT variables) and a status for every minor
nu(W) = det A[W] (W = U or U+z) and pi(U;z,t) = det A[U+z, U+t], where U is a
connected pivot set with |U| <= k and z != t in dU = N(U) - U.  Admissible: a
minor that is the zero polynomial has status 0, a single monomial status 1
(classified exactly, for every loop pattern on the diagonal positions).
Rows: Nh(u) for every u, and for every pivot set U with nu(U) = 1 and z in dU,
  Nh_U(z) = {z : nu(U+z)} + {t in dU - z : pi(U;z,t)} + (N(z) - N[U]).
A seed B (plus the 'fixed' vertices) fails iff some fort avoids it.

value(G, k, target, fixed) decides whether some admissible configuration makes
every seed of size target-1 (outside fixed) fail, i.e. whether the depth-k
value (with 'fixed' given free) is >= target.  Lazy: the solver proposes a
configuration, we look for a forcing seed, and add 'this seed fails' clauses.
"""
import itertools, sys
import networkx as nx
from pysat.solvers import Cadical153

def connected_sets(G, k):
    out = {frozenset([u]) for u in G}; fr = set(out)
    for _ in range(k - 1):
        new = set()
        for S in fr:
            for u in set().union(*(set(G[x]) for x in S)) - S: new.add(S | {u})
        new -= out; out |= new; fr = new
    return out

def det_poly(G, L, R, C):
    """det A[R,C] as a dict monomial -> coefficient; monomial = sorted tuple of
    variable names ('d',i) or ('e',i,j)."""
    poly = {}
    R = list(R); C = list(C)
    for perm in itertools.permutations(range(len(C))):
        mono = []; ok = True
        for i, j in enumerate(perm):
            a, b = R[i], C[j]
            if a == b:
                if a in L: mono.append(('d', a))
                else: ok = False; break
            elif G.has_edge(a, b): mono.append(('e',) + tuple(sorted((a, b), key=str)))
            else: ok = False; break
        if not ok: continue
        inv = sum(1 for x in range(len(perm)) for y in range(x + 1, len(perm)) if perm[x] > perm[y])
        m = tuple(sorted(mono, key=str))
        poly[m] = poly.get(m, 0) + (-1) ** inv
    return {m: c for m, c in poly.items() if c != 0}

class Deep:
    def __init__(self, G, k, fixed_loops=None):
        self.G = G; self.V = sorted(G); self.k = k; self.nv = 0
        self.loopvar = {u: self.new() for u in self.V}
        self.minvar = {}; self.clauses = []
        self.fixed_loops = fixed_loops
        if fixed_loops is not None:
            for u in self.V:
                self.clauses.append([self.loopvar[u] if u in fixed_loops else -self.loopvar[u]])
        self.rows = []   # (guard literal or True, {col: literal or True})
        G = self.G
        for z in self.V:
            sup = {t: True for t in G[z]}; sup[z] = self.loopvar[z]
            self.rows.append((True, sup))
        for U in connected_sets(G, k):
            g = self.minor(U, U)
            if g is False: continue
            NU = set().union(*(set(G[x]) for x in U)) - U
            for z in NU:
                sup = {}
                e = self.minor(U | {z}, U | {z})
                if e is not False: sup[z] = e
                for t in NU - {z}:
                    e2 = self.minor(U | {z}, U | {t})
                    if e2 is not False: sup[t] = e2
                for t in set(G[z]) - NU - U - {z}: sup[t] = True
                self.rows.append((g, sup))

    def new(self):
        self.nv += 1; return self.nv

    def minor(self, R, C):
        """literal (or True/False) for 'det A[R,C] != 0', with admissibility clauses"""
        R = frozenset(R); C = frozenset(C)
        key = frozenset([(R, C), (C, R)])
        if key in self.minvar: return self.minvar[key]
        D = sorted(R & C, key=str)
        Rl = sorted(R, key=str); Cl = sorted(C, key=str)
        classes = {}
        for pat in itertools.product((0, 1), repeat=len(D)):
            L = {d for d, p in zip(D, pat) if p}
            P = det_poly(self.G, L, Rl, Cl)
            classes[pat] = 0 if not P else (1 if len(P) == 1 else None)
        if self.fixed_loops is not None:
            pat = tuple(1 if d in self.fixed_loops else 0 for d in D)
            c = classes[pat]
            lit = (False if c == 0 else True if c == 1 else self.new())
            self.minvar[key] = lit; return lit
        vals = set(classes.values())
        if vals == {0}: lit = False
        elif vals == {1}: lit = True
        else:
            lit = self.new()
            for pat, c in classes.items():
                if c is None: continue
                cond = [-self.loopvar[d] if p else self.loopvar[d] for d, p in zip(D, pat)]
                self.clauses.append(cond + ([lit] if c == 1 else [-lit]))
        self.minvar[key] = lit; return lit

    # ---- evaluation of a concrete assignment
    def concrete_rows(self, model):
        val = lambda l: l if isinstance(l, bool) else ((abs(l) <= len(model) and model[abs(l) - 1] > 0) == (l > 0))
        out = []
        for g, sup in self.rows:
            if not val(g): continue
            s = frozenset(c for c, l in sup.items() if val(l))
            out.append(s)
        return list(set(out))

    @staticmethod
    def closure(rows, S):
        S = set(S); ch = True
        while ch:
            ch = False
            for r in rows:
                w = r - S
                if len(w) == 1: S |= w; ch = True
        return S

    def fort_clauses(self, B):
        """clauses: some nonempty fort avoids B (B includes the fixed vertices)"""
        rest = [u for u in self.V if u not in B]
        f = {u: self.new() for u in rest}
        cl = [[f[u] for u in rest]]
        for g, sup in self.rows:
            cols = [c for c in rest if c in sup]
            if not cols: continue
            q = {}
            for c in cols:
                if sup[c] is True: q[c] = f[c]
                else:
                    x = self.new(); q[c] = x
                    cl.append([-x, f[c]]); cl.append([-x, sup[c]])
            for c in cols:
                c1 = [-f[c]]
                if g is not True: c1.append(-g)
                if sup[c] is not True: c1.append(-sup[c])
                c1 += [q[c2] for c2 in cols if c2 != c]
                cl.append(c1)
        return cl

    def decide(self, target, fixed=(), pool=None, maxcuts=8, verbose=False):
        """True (and a model) if some admissible configuration has value >= target,
        where value = least |B|, B inside pool (default V - fixed), with B + fixed forcing."""
        fixed = set(fixed)
        pool = [u for u in (pool if pool is not None else self.V) if u not in fixed]
        b = target - 1
        V = set(self.V)
        if b < 0: return True, None
        with Cadical153(bootstrap_with=self.clauses) as s:
            it = 0
            while True:
                it += 1
                if not s.solve(): return False, it
                model = s.get_model()
                rows = self.concrete_rows(model)
                cuts = 0
                for B in itertools.combinations(pool, b):
                    if self.closure(rows, set(B) | fixed) >= V:
                        for c in self.fort_clauses(set(B) | fixed): s.add_clause(c)
                        cuts += 1
                        if cuts >= maxcuts: break
                if cuts == 0: return True, model
                if verbose and it % 50 == 0: print('  iter', it, file=sys.stderr, flush=True)

    def describe(self, model):
        val = lambda l: l if isinstance(l, bool) else ((abs(l) <= len(model) and model[abs(l) - 1] > 0) == (l > 0))
        L = [u for u in self.V if val(self.loopvar[u])]
        return L

def value(G, k, fixed=(), lo=0, hi=None, fixed_loops=None, verbose=False):
    D = Deep(G, k, fixed_loops)
    t = lo
    best = None
    hi = hi if hi is not None else len(G)
    while t + 1 <= hi:
        ok, m = D.decide(t + 1, fixed, verbose=verbose)
        if not ok: break
        t += 1; best = m
    return t, D, best

if __name__ == '__main__':
    g6 = sys.argv[1]; k = int(sys.argv[2])
    G = nx.from_graph6_bytes(g6.encode())
    print(g6, 'depth', k, 'value', value(G, k)[0])
