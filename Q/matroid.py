"""The matroid bound of Deaett for the graph Q in Section sec:beyond of schur.tex.

    python3 matroid.py                 checks Q, with K_{3,3,3} as a control
    python3 matroid.py GRAPH6 T        the loop sets that are left for a graph G with Zh(G) = T

Let A be a symmetric matrix with graph G, loop set L and nullity T, where T = Zh(G) is the largest nullity that is possible. In the
matroid given by the columns of A, the zero set of every row of A is a flat. So if no loop set L has a matroid of rank n - T on V(G)
with this property, then M(G) < T. A loop set for which some T - 1 vertices color every vertex with the loop rule is skipped, since
then the nullity is less than T.

For each remaining loop set the question is given to a SAT solver in two ways that share no code, one with a variable for every
independent set and one with a variable for every basis. When there is a matroid, it is checked against the axioms.
The program needs python-sat. The run for Q takes about 10 seconds."""
import sys
from itertools import combinations

from pysat.solvers import Solver


def graph(s):
    n, bits = ord(s[0]) - 63, "".join(format(ord(c) - 63, "06b") for c in s[1:])
    N = {v: set() for v in range(n)}
    for b, (i, j) in zip(bits, ((i, j) for j in range(n) for i in range(j))):
        if b == "1":
            N[i].add(j)
            N[j].add(i)
    return N


def colors(rows, B):
    """does the loop rule color every vertex from B? rows are the supports of the rows"""
    blue, change = set(B), True
    while change:
        change = False
        for r in rows:
            if len(r - blue) == 1:
                blue |= r
                change = True
    return len(blue) == len(rows)


def axioms(n, r):
    """clauses for the independent sets of a matroid of rank r on n elements, and the variables of the sets of size at most r"""
    var = {frozenset(S): 0 for k in range(r + 1) for S in combinations(range(n), k)}
    for i, S in enumerate(var):
        var[S] = i + 1
    clauses = [[var[frozenset()]], [x for S, x in var.items() if len(S) == r]]
    for I, x in var.items():
        clauses += [[-x, var[I - {a}]] for a in I]                                  # subsets of independent sets
        if 0 < len(I) < r:                                                          # augmentation, |J - I| = 2 and |I - J| = 1
            for a in I:
                for b, c in combinations(set(range(n)) - I, 2):
                    clauses.append([-x, -var[I - {a} | {b, c}], var[I | {b}], var[I | {c}]])
    return clauses, var


def zero_set_is_flat(n, r, var, row):
    """clauses that say that the complement F of row is a flat: if I is a basis of F, then I + e is independent for every e in row"""
    F, clauses = set(range(n)) - row, []
    for I, x in var.items():
        if I <= F and row:
            if len(I) == r:
                clauses.append([-x])
            else:
                clauses += [[-x] + [var[I | {f}] for f in F - I] + [var[I | {e}]] for e in row]
    return clauses


def by_independent_sets(rows, r):
    n = len(rows)
    clauses, var = axioms(n, r)
    for row in rows:
        clauses += zero_set_is_flat(n, r, var, row)
    return clauses, {S: x for S, x in var.items() if len(S) == r}


def by_bases(rows, r):
    n = len(rows)
    var = {frozenset(S): i + 1 for i, S in enumerate(combinations(range(n), r))}
    clauses, top = [list(var.values())], len(var)
    for B in var:                                                                   # basis exchange
        for D in var:
            clauses += [[-var[B], -var[D]] + [var[B - {x} | {y}] for y in D - B] for x in B - D]
    for row in rows:
        F = frozenset(range(n)) - row
        for e in row:                                                               # for some s, F has rank s and F + e has rank s + 1
            ranks = range(top + 1, top + r + 1)
            top += r
            clauses.append(list(ranks))
            for s, q in enumerate(ranks):
                clauses += [[-q, -x] for B, x in var.items() if len(B & F) > s]
                clauses.append([-q] + [x for B, x in var.items() if e in B and len(B & F) == s])
    return clauses, var


def is_matroid(bases, rows):
    """check basis exchange and the flats for a list of bases"""
    M, n = set(bases), len(rows)

    def rank(S):
        return max(len(S & B) for B in M)
    if not M or not all(any(B - {x} | {y} in M for y in D - B) for B in M for D in M for x in B - D):
        return False
    return all(rank(set(range(n)) - row | {e}) == rank(set(range(n)) - row) + 1 for row in rows for e in row)


def matroid_bound(g, t):
    """the loop sets that are left, each with True if there is a matroid of rank n - t"""
    N, answers = graph(g), []
    n = len(N)
    for k in range(n + 1):
        for L in combinations(range(n), k):
            rows = [frozenset(N[v] | ({v} if v in L else set())) for v in range(n)]
            if any(colors(rows, B) for B in combinations(range(n), t - 1)):
                continue
            found = []
            for encode, solver in ((by_independent_sets, "cadical153"), (by_bases, "glucose4")):
                clauses, sets = encode(rows, n - t)
                with Solver(name=solver, bootstrap_with=clauses) as s:
                    found.append(s.solve())
                    if found[-1]:
                        model = set(x for x in s.get_model() if x > 0)
                        assert is_matroid([B for B, x in sets.items() if x in model], rows)
            assert found[0] == found[1]
            answers.append((L, found[0]))
    return answers


def check(text, ok):
    print(("ok    " if ok else "FAIL  ") + text, flush=True)
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    if len(sys.argv) == 3:
        for L, found in matroid_bound(sys.argv[1], int(sys.argv[2])):
            print("loops", ",".join(map(str, L)) or "none", "a matroid exists" if found else "no matroid")
        sys.exit()
    left = matroid_bound("HFzf~z{", 7)
    check("K_{3,3,3}: a matroid of rank 2 exists for the loop set with no loops, so the bound is 7", left == [((), True)])
    left = matroid_bound("JCOf?wytVw?", 6)
    every, two = set(range(11)), {6, 9}
    check("Q: 6 vertices are needed with the loop rule for the four loop sets in the proof of prop:Q",
          len(left) == 4 and all(every - set(L) <= two for L, _ in left))
    check("Q: none of the four loop sets has a matroid of rank 5, so M(Q) <= 5", not any(found for _, found in left))
