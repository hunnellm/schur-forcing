"""Checks for the graph F of order 9 (Proposition prop:F in schur.tex), in the labels v_1, ..., v_9 of the paper.

    python3 check_F.py              checks the steps of the proof (Python standard library only)
    python3 check_F.py SINGULAR     also runs the test of Corollary cor:tritest(a), where SINGULAR is the path of the program

F is K_3 square K_3, whose rows are 123, 456, 789 and whose columns are 147, 258, 369, with the edge v_6 v_7 added.
"""
import itertools
import subprocess
import sys
import time
from fractions import Fraction

V = range(1, 10)
ROWS = [(1, 2, 3), (4, 5, 6), (7, 8, 9)]
LINES = ROWS + list(zip(*ROWS))
N0 = {v: {w for line in LINES if v in line for w in line} - {v} for v in V}      # neighborhoods in K_3 square K_3
N = {v: N0[v] | ({7} if v == 6 else {6} if v == 7 else set()) for v in V}        # neighborhoods in F
EDGES = [(i, j) for i in V for j in V if i < j and j in N[i]]
MATRIX = [[0, 1, 1, -1, 0, 0, 1, 0, 0], [1, 0, 1, 0, -1, 0, 0, 1, 0], [1, 1, 0, 0, 0, -1, 0, 0, 1],
          [-1, 0, 0, 0, 1, 1, 1, 0, 0], [0, -1, 0, 1, 0, 1, 0, 1, 0], [0, 0, -1, 1, 1, -1, 1, 0, 1],
          [1, 0, 0, 1, 0, 1, -1, 1, 1], [0, 1, 0, 0, 1, 0, 1, 0, 1], [0, 0, 1, 0, 0, 1, 1, 1, 0]]


def check(text, ok):
    print(("ok    " if ok else "FAIL  ") + text, flush=True)
    if not ok:
        sys.exit(1)


def rank(M):
    M = [[Fraction(x) for x in row] for row in M]
    r = 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        for i in range(r + 1, len(M)):
            f = M[i][c] / M[r][c]
            M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r


def graph6_edges(s):
    n, bits = ord(s[0]) - 63, "".join(format(ord(c) - 63, "06b") for c in s[1:])
    return n, {(i, j) for k, (i, j) in enumerate((i, j) for j in range(n) for i in range(j)) if bits[k] == "1"}


def terms(R, C):
    """Number of terms of det A[R, C] as a polynomial, when every vertex is looped."""
    polys = {0: {(): 1}}
    for i in R:
        new = {}
        for mask, P in polys.items():
            for c, j in enumerate(C):
                if mask >> c & 1 or not (i == j or j in N[i]):
                    continue
                sign = -1 if bin(mask >> (c + 1)).count("1") % 2 else 1
                Q = new.setdefault(mask | 1 << c, {})
                for m, k in P.items():
                    m = tuple(sorted(m + ((min(i, j), max(i, j)),)))
                    Q[m] = Q.get(m, 0) + sign * k
        polys = new
    return sum(1 for k in polys.get((1 << len(C)) - 1, {}).values() if k)


def connected(U):
    seen, todo = {min(U)}, [min(U)]
    while todo:
        for y in (N[todo.pop()] & U) - seen:
            seen.add(y)
            todo.append(y)
    return seen == U


def closure(B, supports):
    B, changed = set(B), True
    while changed:
        changed = False
        for S in supports:
            if len(S - B) == 1:
                B |= S
                changed = True
    return B


def graph_and_matrix():
    n, E6 = graph6_edges("H{S{iSf")
    check("F is graph6 H{S{iSf, where v_i is vertex i - 1, and has 19 edges",
          n == 9 and len(EDGES) == 19 and {(min(a, b) + 1, max(a, b) + 1) for a, b in E6} == set(EDGES))
    check("the matrix in the proof is symmetric and has graph F",
          all(MATRIX[i - 1][j - 1] == MATRIX[j - 1][i - 1] and (MATRIX[i - 1][j - 1] != 0) == (j in N[i])
              for i in V for j in V if i != j))
    check("its rank is 5, so its nullity is 4", rank(MATRIX) == 5)


def null_vectors():
    """The two null vectors used to show that no symmetric matrix with graph F has nullity at least 5.

    unknowns(D, u) lists the entries that can be nonzero in row u of Ax = 0 when x is zero on D. The diagonal entry counts too."""
    def unknowns(D, u):
        return (N[u] | {u}) - D
    D = {2, 5, 7, 8}
    first = unknowns(D, 8) == {9} and [unknowns(D | {9}, u) for u in (2, 9, 5, 3)] == [{1, 3}, {3, 6}, {4, 6}, {1, 3, 6}]
    check("x = 0 on 2, 5, 7, 8: row 8 gives x_9 = 0, and rows 2, 9, 5, 3 involve x_i for i in 13, 36, 46, 136", first)
    D = {2, 4, 5, 6}
    second = unknowns(D, 5) == {8} and [unknowns(D | {8}, u) for u in (2, 4, 8, 3, 6)] == [{1, 3}, {1, 7}, {7, 9}, {1, 3, 9}, {3, 7, 9}]
    for a36, a39, a67, a69, y7 in itertools.product((-2, 1, 3), repeat=5):
        x6 = Fraction(-a39, a69)                        # row 9 of Ax = 0 with x_3 = 1
        y9 = a36 * x6 / a39                             # row 3 of Ax = 0 minus row 3 of Ay = 0
        second = second and x6 * (a36 + a67 * y7 + a69 * y9) == a67 * x6 * y7
    check("y = 0 on 2, 4, 5, 6: row 5 gives y_8 = 0, rows 2, 4, 8, 3, 6 involve y_i for i in 13, 17, 79, 139, 379, "
          "and row 6 times x_6 is a_67 x_6 y_7", second)


def configuration():
    """The configuration with every vertex looped, nu(W) = 1 only for |W| = 1, and pi = 1 unless it is the zero polynomial."""
    everything = frozenset(V)
    con = [frozenset(U) for s in range(1, 10) for U in itertools.combinations(V, s) if connected(set(U))]
    check("nu(W) has at least two terms for each of the %d connected sets W with |W| >= 2" % sum(len(W) > 1 for W in con),
          all(terms(sorted(W), sorted(W)) >= 2 for W in con if len(W) > 1))

    def status(R, C):
        return int(len(R) == 1) if R == C else int(terms(sorted(R), sorted(C)) > 0)
    supports = {frozenset(N[v] | {v}) for v in V}
    for U in con:                                       # every pivot set, so every depth
        boundary = set().union(*(N[u] for u in U)) - U
        if not status(U, U):
            continue
        for z in boundary:
            supports.add(frozenset({z} if status(U | {z}, U | {z}) else set())
                         | {t for t in boundary - {z} if status(U | {z}, U | {t})} | (N[z] - boundary - U))
    X = {v: frozenset(N0[v] | {v}) for v in V}
    Y = {v: everything - N0[v] for v in V}
    listed = ({X[v] for v in V if v not in (6, 7)} | {Y[v] for v in V if v not in (4, 9)}
              | {X[6] | {7}, X[7] | {6}, Y[4] | {6}, Y[4] | {7}, Y[9] | {6}, Y[9] | {7}, frozenset({1, 3, 4, 5, 8, 9})})
    check("the neighborhoods from the definition, at every depth, are the 21 sets listed in the proof",
          supports == listed and len(listed) == 21)
    family = list(X.values()) + list(Y.values())
    check("the 18 sets X_v and Y_v are different, have size 5, and meet pairwise in at most 3 vertices",
          len(set(family)) == 18 and {len(S) for S in family} == {5}
          and max(len(S & T) for S, T in itertools.combinations(family, 2)) == 3)
    check("each of the 18 sets contains one of v_2, v_6, v_7", all(S & {2, 6, 7} for S in family))
    check("no set of 4 vertices colors F, by brute force",
          not any(closure(B, supports) == everything for B in itertools.combinations(V, 4)))
    B = {1, 2, 3, 4, 5}
    for v, w in [(1, 7), (2, 8), (4, 6), (3, 9)]:
        check("v_%d forces v_%d" % (v, w), v in B and N[v] - B == {w})
        B.add(w)
    check("so {v_1, ..., v_5} is a zero forcing set", B == everything)


def triangle_test(singular, edges):
    """Corollary cor:tritest(a) for B = {v_1, ..., v_5}: is 1 in the ideal generated by I_T and the inverses of the edge variables?

    B and its forces are the same for F and for K_3 square K_3."""
    R, C = [1, 2, 4, 3], [7, 8, 6, 9]
    tree = [(1, 7), (2, 8), (4, 6), (3, 9), (1, 2), (1, 3), (1, 4), (2, 5)]
    free = [e for e in edges if e not in tree]
    names = {e: "1" for e in tree} | {e: "e%d%d" % e for e in free} | {(v, v): "d%d" % v for v in V}

    def program():
        variables = ["i%d%d" % e for e in free] + ["e%d%d" % e for e in free] + ["d%d" % v for v in V]
        lines = ['LIB "general.lib";', "ring r = 0, (%s), dp;" % ",".join(variables), "matrix A[9][9];"]
        for (i, j), a in names.items():
            lines += ["A[%d,%d] = %s; A[%d,%d] = %s;" % (i, j, a, j, i, a)]
        lines.append("ideal I = %s;" % ", ".join("i%d%d*e%d%d - 1" % (e + e) for e in free))
        for v in V:
            for b in range(1, 6):
                if v not in R:
                    lines.append("I = I, det(submat(A, intvec(%s), intvec(%s)));"
                                 % (",".join(map(str, R + [v])), ",".join(map(str, C + [b]))))
        return "\n".join(lines + ["option(redSB);", "ideal J = slimgb(I);", "print(reduce(1, J));", "quit;"])
    out = subprocess.run([singular, "-q"], input=program(), capture_output=True, text=True, timeout=3600).stdout.split()
    if out not in (["0"], ["1"]):
        sys.exit("unexpected output from Singular: %s" % out)
    return out == ["0"]


if __name__ == "__main__":
    graph_and_matrix()
    null_vectors()
    configuration()
    if len(sys.argv) > 1:
        start = time.time()
        check("cor:tritest(a) for F: 1 is in the ideal, so no complex symmetric matrix with graph F has nullity 5",
              triangle_test(sys.argv[1], EDGES))
        check("control, K_3 square K_3: 1 is not in the ideal, so nullity 5 is attained",
              not triangle_test(sys.argv[1], [e for e in EDGES if e != (6, 7)]))
        print("      the two Groebner bases took %.1f s" % (time.time() - start))
    else:
        print("      cor:tritest(a) was not run; give the path of Singular to run it")
