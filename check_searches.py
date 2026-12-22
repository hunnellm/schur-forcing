"""Exhaustive searches that confirm the statements about G_0 and E_1 in schur.tex, in the labels v_1, ..., v_n of the paper (vertex i - 1 of the graph6 string is v_i).

    python3 check_searches.py       Python standard library only, runs in about a second

Loop rule: if exactly one vertex w of the enhanced neighborhood of z is white, then w becomes blue (z need not be blue).
"""
import itertools
import sys


def check(where, text, ok):
    print("%s  %-13s  %s" % ("ok  " if ok else "FAIL", where, text), flush=True)
    if not ok:
        sys.exit(1)


def graph(s):
    """The neighborhoods of the graph with graph6 string s, with vertices 1, ..., n."""
    n, bits = ord(s[0]) - 63, "".join(format(ord(c) - 63, "06b") for c in s[1:])
    N = {v: set() for v in range(1, n + 1)}
    for bit, (i, j) in zip(bits, ((i, j) for j in range(1, n + 1) for i in range(1, j))):
        if bit == "1":
            N[i].add(j)
            N[j].add(i)
    return N


def color(N, L, B, rule="loop"):
    """The blue vertices at the end. rule is "loop", "standard" (only blue vertices force) or "odd" (loop and odd cycle rule)."""
    blue = set(B)
    while True:
        old = len(blue)
        for z in N:
            if rule == "standard":
                white = N[z] - blue if z in blue else set()
            else:
                white = (N[z] | {z} if z in L else N[z]) - blue
            if len(white) == 1:
                blue |= white
        if len(blue) == old and rule == "odd":
            todo = set(N) - blue
            while todo:
                C, stack = set(), [min(todo)]
                while stack:
                    v = stack.pop()
                    if v not in C:
                        C.add(v)
                        stack += N[v] & todo - C
                todo -= C
                if len(C) % 2 and len(C) > 1 and not C & L and all(len(N[v] & C) == 2 for v in C):
                    blue |= C
        if len(blue) == old:
            return blue


def forcing_sets(N, L, size, rule="loop"):
    return [set(B) for B in itertools.combinations(N, size) if len(color(N, L, B, rule)) == len(N)]


def number(N, L=frozenset(), rule="loop"):
    return next(m for m in range(len(N) + 1) if forcing_sets(N, L, m, rule))


def loop_sets(N):
    return (set(L) for m in range(len(N) + 1) for L in itertools.combinations(N, m))


def nullity_mod(M, p):
    """Nullity of an integer matrix over the field with p elements, which is at least its nullity over the rationals."""
    M, r = [[x % p for x in row] for row in M], 0
    for c in range(len(M[0])):
        q = next((i for i in range(r, len(M)) if M[i][c]), None)
        if q is None:
            continue
        M[r], M[q] = M[q], M[r]
        inverse = pow(M[r][c], -1, p)
        for i in range(r + 1, len(M)):
            f = M[i][c] * inverse
            M[i] = [(a - f * b) % p for a, b in zip(M[i], M[r])]
        r += 1
    return len(M[0]) - r


def three_vertices(G):
    """The proof in prop:G0 that no 3 vertices color G_0, for each of the 32 loop sets that contain 3, 4, 5, 7."""
    V = set(G)
    f = {1: 1, 2: 8, 8: 2, 3: 5, 5: 3, 4: 7, 7: 4, 6: 9, 9: 6}
    Z = {1, 3, 4, 6, 8}
    check("prop:G0", "(2 8)(3 5)(4 7)(6 9) is an automorphism of G_0, and it maps some vertex of {1, 3, 4, 6, 8} to each vertex",
          all({f[w] for w in G[v]} == G[f[v]] for v in V) and Z | {f[z] for z in Z} == V)
    sets = [{1, 3, 6, 8, 9}, {2, 3, 4, 6, 8}, {3, 5, 6, 8}, {3, 6, 7, 8}, {1, 2, 4, 7, 8}]
    four = {1: {4, 6, 7, 9}, 4: {1, 4, 7, 8}, 6: {1, 3, 8, 9}, 8: {2, 3, 4, 6}}
    closed = covered = True
    for more in loop_sets({v: None for v in (1, 2, 6, 8, 9)}):
        L = {3, 4, 5, 7} | more
        N = {v: G[v] | ({v} if v in L else set()) for v in V}
        family = sets + ([] if 1 in L else [{4, 6, 7, 9}])
        closed = closed and all(color(G, L, S) == S for S in family)
        for B in map(set, itertools.combinations(V, 3)):
            for z in Z:
                if len(N[z] - B) == 1:                       # z can force when B is blue
                    if z == 3:
                        covered = covered and len(B & {3, 6, 8}) == 2 and any(B <= S for S in sets[:4])
                    else:
                        covered = covered and B < N[z] == four[z] and any(N[z] <= S for S in family)
    check("prop:G0", "the loop rule colors no new vertex from the sets in the proof", closed)
    check("prop:G0", "if a vertex of {1, 3, 4, 6, 8} can force from 3 vertices, then these are in one of the sets, as in the proof", covered)


def g0():
    G = graph("HCQebjK")
    check("fig:G0", "G_0 has order 9 and 15 edges, N(3) = {6, 8}, and 6 and 8 are adjacent",
          len(G) == 9 and sum(map(len, G.values())) == 30 and G[3] == {6, 8} and 8 in G[6])
    check("prop:G0", "{1, 2, 3, 5} is a zero forcing set and Z(G_0) = 4",
          len(color(G, set(), {1, 2, 3, 5}, "standard")) == 9 and number(G, rule="standard") == 4)
    check("prop:G0", "the loop configuration with loops at 3, 4, 5, 7 has zero forcing number 4", number(G, {3, 4, 5, 7}) == 4)
    three_vertices(G)
    check("prop:G0", "Zh(G_0) = 4, over all 512 loop sets", max(number(G, L) for L in loop_sets(G)) == 4)

    with68 = {v: G[v] - {3} for v in G if v != 3}
    without68 = {v: with68[v] - ({8} if v == 6 else {6} if v == 8 else set()) for v in with68}
    first, second = (forcing_sets(H, {4, 5, 6, 7, 8}, 3) for H in (with68, without68))
    check("ex:G0", "%d sets of size 3 work if s_68 is nonzero, %d if s_68 = 0, and none is in both lists" % (len(first), len(second)),
          (len(first), len(second)) == (15, 21) and not any(B in second for B in first))
    check("ex:G0", "{1, 2, 4} works only in the first case and {1, 4, 6} only in the second",
          {1, 2, 4} in first and {1, 2, 4} not in second and {1, 4, 6} in second and {1, 4, 6} not in first)

    check("sec:oddcycles", "the loop configuration of G_0 with every vertex looped has zero forcing number 4", number(G, set(G)) == 4)
    check("sec:oddcycles", "Zh_oc(G_0) = 4, over all 512 loop sets", max(number(G, L, "odd") for L in loop_sets(G)) == 4)


def e1():
    G = graph("G}iA@?")
    edges = {(i, j) for i in G for j in G[i] if i < j}
    check("fig:E1", "E_1 has the 10 edges in the figure",
          edges == {(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 7), (3, 5), (3, 8)})
    check("ex:E1", "Z(E_1) = 3", number(G, rule="standard") == 3)
    check("ex:E1", "Zh(E_1) = 2, over all 256 loop sets", max(number(G, L) for L in loop_sets(G)) == 2)
    A = [[int(j in G[i]) for j in G] for i in G]
    kernel = [[0, 0, 0, 1, 0, -1, -1, 0], [0, 0, 0, 0, 1, -1, 0, -1]]
    check("ex:E1", "the adjacency matrix of E_1 has nullity 2",
          nullity_mod(A, 10007) == 2 and all(sum(a * x for a, x in zip(row, k)) == 0 for row in A for k in kernel))


if __name__ == "__main__":
    g0()
    e1()
