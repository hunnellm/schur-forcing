"""Checks prop:Qprime of schur.tex, on the graph Q' of order 17 that is built from Q and K_{3,3,3}.

    python3 check_Qprime.py

It uses the labels v_1, ..., v_17 of the paper. The matrices are checked with exact arithmetic and the zero forcing numbers by brute
force. For the depth 2 number it runs ../deep.py, which needs networkx and python-sat, and for the methods in thm:Q(a)-(c) it compiles
and runs ../census/methods.c, which takes about five minutes. The matrices for Q - v are in neighbors.jsonl."""
import json, os, subprocess, sys
from fractions import Fraction
from itertools import combinations

from check_Q import D, E as EDGES_Q, MATRIX, check, edges, mask, number_at_most

os.chdir(os.path.dirname(os.path.abspath(__file__)))
G6 = "PCOf?wytVw?I?S@D_aoIN@Pw"
PARTS = [(6, 12, 13), (8, 14, 15), (10, 16, 17)]
SHARED = (6, 8, 10)


def rank(A):
    A, r = [[Fraction(x) for x in row] for row in A], 0
    for c in range(len(A[0]) if A else 0):
        p = next((i for i in range(r, len(A)) if A[i][c]), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        for i in range(r + 1, len(A)):
            if A[i][c]:
                f = A[i][c] / A[r][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        r += 1
    return r


def has_graph(A, vertices, E):
    """is the entry (u, v), for u != v, nonzero exactly when uv is an edge?"""
    return all((A[i][j] != 0) == ((min(u, v), max(u, v)) in E) for i, u in enumerate(vertices) for j, v in enumerate(vertices) if u != v)


def total(vertices, *terms):
    """the sum of matrices, each given as a dictionary with keys (u, v)"""
    return [[sum(t.get((u, v), 0) for t in terms) for v in vertices] for u in vertices]


def tripartite(c, sign=1):
    """c K_1, or c K_2 if sign = -1. The rows and columns are indexed by the vertices in PARTS."""
    return {(u, v): c * (sign if (i, j) == (2, 1) else 1) for i, P in enumerate(PARTS) for j, R in enumerate(PARTS) if i != j for u in P for v in R}


def tripartite_minus(c, v):
    """c times a symmetric matrix of rank 2 with graph K_{3,3,2}, on the vertices in PARTS without v. With the bilinear form
    <(a,b),(x,y)> = ay + bx, the two parts of size 3 are (1,0) and (0,1), and the vertices in the part of size 2 are (1,1) and (1,-1)."""
    small = next(P for P in PARTS if v in P)
    big = [P for P in PARTS if P != small]
    vector = {u: x for P, x in zip(big, ((1, 0), (0, 1))) for u in P} | dict(zip([u for u in small if u != v], ((1, 1), (1, -1))))
    return {(u, w): c * (x[0] * y[1] + x[1] * y[0]) for u, x in vector.items() for w, y in vector.items()}


def gram(V, D, labels):
    """V^T D V as a dictionary, where the rows of V here are the columns of the matrix V in the paper"""
    return {(a, b): sum(d * x * y for d, x, y in zip(D, V[i], V[j])) for i, a in enumerate(labels) for j, b in enumerate(labels)}


if __name__ == "__main__":
    n, E = edges(G6)
    V = range(1, n + 1)
    parts = {(min(u, v), max(u, v)) for P, R in combinations(PARTS, 2) for u in P for v in R}
    check("Q' has order 17 and 48 edges, and it is the union of Q and K_{3,3,3} on the triangle v_6 v_8 v_10",
          n == 17 and len(E) == 48 and E == EDGES_Q | parts and EDGES_Q & parts == set(combinations(SHARED, 2)))

    N = {v: {a + b - v for a, b in E if v in (a, b)} for v in V}

    def connected(S):
        seen, todo = set(), [min(S)]
        while todo:
            v = todo.pop()
            if v not in seen:
                seen.add(v)
                todo += N[v] & S
        return seen == S
    check("Q' is 3-connected", all(connected(set(V) - set(S)) for k in (0, 1, 2) for S in combinations(V, k)))

    A = gram(list(zip(*MATRIX)), D, range(1, 12))
    loops = set(range(1, 12))
    S1, S2 = total(V, A, tripartite(7)), total(V, A, tripartite(7, -1))
    check("A + 7 K_1 is symmetric with graph Q' and rank 9, so M(Q') >= 8",
          has_graph(S1, V, E) and S1 == [list(r) for r in zip(*S1)] and rank(S1) == 9)
    check("A + 7 K_2 has nonzero entries in the same places and rank 8, so the matroid bound is at least 9",
          rank(S2) == 8 and all((x != 0) == (y != 0) for r, s in zip(S1, S2) for x, y in zip(r, s))
          and {v for v in V if S1[v - 1][v - 1]} == loops)

    rows = [mask(N[v] | ({v} if v in loops else set())) for v in V]
    check("the loop set {v_1, ..., v_11} needs at least 10 vertices with the loop rule, so Zh(Q') >= 10", not number_at_most(rows, n, 9))

    def colors(B):
        blue, change = set(B), True
        while change:
            change = False
            for v in sorted(blue):
                w = N[v] - blue
                if len(w) == 1:
                    blue, change = blue | w, True
        return len(blue) == n
    check("some 10 vertices form a zero forcing set, so Zh(Q') = Z(Q') = 10", any(colors(B) for B in combinations(V, 10)))

    less = {x["H"]: x for x in map(json.loads, open("neighbors.jsonl"))}
    ok = True
    for v in V:                                                         # M(Q' - v) >= 8
        rest = [u for u in V if u != v]
        if v <= 11:
            x = less["Q - v_%d" % v]
            first = gram(x["V"], x["D"], [u for u in range(1, 12) if u != v])
        else:
            first = A
        second = tripartite if v <= 11 and v not in SHARED else lambda c: tripartite_minus(c, v)
        B = next(B for c in range(1, 100) for B in [total(rest, first, second(c))] if has_graph(B, rest, {e for e in E if v not in e}))
        ok = ok and B == [list(r) for r in zip(*B)] and len(rest) - rank(B) >= (9 if v in SHARED else 8)
    check("for every v there is a symmetric matrix with graph Q' - v and nullity at least 8, and at least 9 if v is v_6, v_8 or v_10", ok)

    out = subprocess.run([sys.executable, "../deep.py", G6, "2"], capture_output=True, text=True, check=True).stdout
    check("Zh_S^(2)(Q') = 8, by deep.py", out.split() == [G6, "depth", "2", "value", "8"])

    subprocess.run(["cc", "-O3", "-o", "../census/methods", "../census/methods.c"], check=True)
    out = subprocess.run(["../census/methods", "2", ",".join(str(v - 1) for v in sorted(loops))], input=G6 + " 8\n",
                         capture_output=True, text=True, check=True).stdout
    check("the methods in thm:Q(a)-(c), with q = 4, do not give 8 for the loop set {v_1, ..., v_11}", out.split()[2] == ">=1")
