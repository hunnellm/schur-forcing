"""Independent pure-Python implementation of Schur forcing Zhat_S (depth 1).

Written from the definition in zhat-ccrules.tex, sharing no code with sch.c:
a configuration is (L, sigma, tau); every vertex z has its enhanced
neighborhood, and every pair (y, z) with y looped and z adjacent to y has the
Schur neighborhood
    N_y(z) = ((N(z) ^ N(y)) - {y, z})  |  {t in N(z) & N(y) : tau_y(z,t) = 1}
             |  ({z} if z unlooped or sigma(yz) = 1).
A vertex set S forces w if some neighborhood has exactly one vertex outside S,
namely w.  Z_S(L) <= k is decided by recursion over the statuses: a status is
fixed only when it decides whether some neighborhood forces.

Usage: python3 schur_check.py graph6 ...   (prints graph6, Zhat, Zhat_S)
"""
import sys, itertools
import networkx as nx

def statuses_of(G, L):
    """All free statuses with, for each, the neighborhoods that depend on it."""
    nb = {u: set(G[u]) for u in G}
    hoods = []                     # list of (definite set, {vertex: status key})
    for z in G:
        hoods.append((set(nb[z]) | ({z} if z in L else set()), {}))
    for y in L:
        for z in nb[y]:
            definite = (nb[z] ^ nb[y]) - {y, z}
            dep = {}
            if z not in L: definite.add(z)
            else: dep[z] = ('s', frozenset((y, z)))
            for t in nb[z] & nb[y]:
                dep[t] = ('t', y, frozenset((z, t)))
            hoods.append((definite, dep))
    return hoods

def closure(G, hoods, assign, S):
    S = set(S); ch = True
    while ch:
        ch = False
        for definite, dep in hoods:
            white = [w for w in definite if w not in S]
            if len(white) > 1: continue
            und = False
            for t, key in dep.items():
                if t in S: continue
                v = assign.get(key)
                if v is None: und = True
                elif v == 1: white.append(t)
            if len(white) == 1 and not und:
                S.add(white[0]); ch = True
    return S

def seed_works(G, hoods, assign, S, queried):
    """True if S colors everything for every completion of assign."""
    S = closure(G, hoods, assign, S)
    if len(S) == G.number_of_nodes(): return True
    for definite, dep in hoods:
        white = [w for w in definite if w not in S]
        if len(white) > 1: continue
        known = sum(1 for t, k in dep.items() if t not in S and assign.get(k) == 1)
        if len(white) + known > 1: continue
        und = [k for t, k in dep.items() if t not in S and k not in assign]
        if und:
            key = und[0]; queried.add(key)
            return all(seed_works(G, hoods, {**assign, key: v}, S, queried) for v in (1, 0))
    return False

def covered(G, hoods, assign, k):
    q = set()
    for B in itertools.combinations(list(G), k):
        if seed_works(G, hoods, assign, B, q): return True
    q -= set(assign)
    if not q: return False
    key = sorted(q, key=str)[0]
    return all(covered(G, hoods, {**assign, key: v}, k) for v in (1, 0))

def loop_z_le(G, L, k):
    nb = {u: set(G[u]) | ({u} if u in L else set()) for u in G}
    for B in itertools.combinations(list(G), k):
        S = set(B); ch = True
        while ch:
            ch = False
            for u in G:
                w = nb[u] - S
                if len(w) == 1: S |= w; ch = True
        if len(S) == G.number_of_nodes(): return True
    return False

def values(G):
    V = list(G); zh = zs = 0
    for r in range(len(V) + 1):
        for L in itertools.combinations(V, r):
            L = set(L)
            while not loop_z_le(G, L, zh): zh += 1
            while not (loop_z_le(G, L, zs) or covered(G, statuses_of(G, L), {}, zs)): zs += 1
    return zh, zs

for s in sys.argv[1:]:
    G = nx.from_graph6_bytes(s.encode())
    print(s, *values(G), flush=True)
