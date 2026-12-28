"""The matroid bound for a list of graphs: does it show that M(G) < Zh(G)?

    python3 matroids.py zh.txt matroids.jsonl        each line of zh.txt is a graph6 string and Zh
    python3 matroids.py check                        compares matroids.jsonl with the classes of thm:threeclasses

The bound is explained in ../Q/matroid.py. In the output, "loops" is a loop set for which there is a matroid of rank n - Zh in which
the zero set of every row is a flat, or null if there is none. In the second case M(G) < Zh(G). "tried" is the number of loop sets that
were given to the SAT solver. The program needs python-sat."""
import json, os, sys
from itertools import combinations

from pysat.solvers import Solver

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "Q"))
from matroid import axioms, colors, graph, zero_set_is_flat


def test(g, t):
    N = graph(g)
    n = len(N)
    r, tried = n - t, 0
    clauses, var = axioms(n, r)
    top = len(var)
    with Solver(name="cadical153", bootstrap_with=clauses) as s:
        # the variable top + 2v + 1 or top + 2v + 2 switches on the condition for row v, without or with a loop at v
        for v in range(n):
            for loop in (0, 1):
                for c in zero_set_is_flat(n, r, var, N[v] | ({v} if loop else set())):
                    s.add_clause(c + [-(top + 2 * v + 1 + loop)])
        for k in range(n + 1):
            for L in combinations(range(n), k):
                rows = [N[v] | ({v} if v in L else set()) for v in range(n)]
                if any(colors(rows, B) for B in combinations(range(n), t - 1)):
                    continue
                tried += 1
                if s.solve(assumptions=[top + 2 * v + 1 + (v in L) for v in range(n)]):
                    return dict(g=g, Zh=t, loops=L, tried=tried)
    return dict(g=g, Zh=t, loops=None, tried=tried)


if __name__ == "__main__":
    if sys.argv[1:] == ["check"]:
        os.chdir(os.path.dirname(os.path.abspath(__file__)))
        settled = {x["g"] for x in map(json.loads, open("matroids.jsonl")) if x["loops"] is None}
        depth = {x["g"]: x["depth"] for x in map(json.loads, open("depth.jsonl"))}
        ok = len(depth) == 580 and len(settled) == 488 and settled == {g for g in depth if depth[g] == 1}
        print("ok   " if ok else "FAIL ", "the matroid bound gives M for the 488 graphs in class (a) and for none of the others")
        sys.exit(not ok)
    with open(sys.argv[2], "w") as f:
        for line in open(sys.argv[1]):
            f.write(json.dumps(test(line.split()[0], int(line.split()[1]))) + "\n")
            f.flush()
