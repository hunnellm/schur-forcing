"""Integer matrices for the lower bounds: for each graph and target nullity m, find integer vectors v_1, ..., v_n of length r = n - m
and a diagonal matrix D with entries 1 and -1 so that A = V^T D V has graph G. Then rank A <= r, so M(G) >= m.

    python3 matrices.py list.txt out.jsonl       list.txt has lines "graph6 m". Each matrix is checked again before it is written."""
import json, math, random, sys
from fractions import Fraction
from groebner import graph


def kernel(rows, r):
    M, piv = [[Fraction(x) for x in row] for row in rows], []
    for c in range(r):
        k = len(piv)
        p = next((i for i in range(k, len(M)) if M[i][c]), None)
        if p is None:
            continue
        M[k], M[p] = M[p], M[k]
        M[k] = [x / M[k][c] for x in M[k]]
        for i in range(len(M)):
            if i != k and M[i][c]:
                M[i] = [a - M[i][c] * b for a, b in zip(M[i], M[k])]
        piv.append(c)
    basis = []
    for f in range(r):
        if f not in piv:
            x = [Fraction(int(i == f)) for i in range(r)]
            for i, c in enumerate(piv):
                x[c] = -M[i][f]
            d = 1
            for a in x:
                d *= a.denominator
            y = [int(a * d) for a in x]
            g = math.gcd(*y)
            basis.append([a // g for a in y])
    return basis


def search(N, r, rng):
    D = [1] * r
    for i in range(rng.randint(0, r)):
        D[i] = -1
    dot = lambda u, v: sum(d * a * b for d, a, b in zip(D, u, v))
    V, order = {}, rng.sample(sorted(N), len(N))
    for v in order:
        K = kernel([[d * a for d, a in zip(D, V[u])] for u in V if u not in N[v]], r)
        for _ in range(30 if K else 0):
            c = [rng.choice((0, 0, 1, -1, 2, -2) if rng.random() < .5 else (1, -1, 2, -2, 3)) for _ in K]
            x = [sum(a * b[i] for a, b in zip(c, K)) for i in range(r)]
            if any(x) and max(map(abs, x)) < 10 ** 6 and all(dot(x, V[u]) for u in V if u in N[v]):
                V[v] = x
                break
        else:
            return None
    return D, [V[v] for v in sorted(N)]


def has_graph(N, D, V):
    return all((sum(d * a * b for d, a, b in zip(D, V[i], V[j])) != 0) == (j in N[i]) for i in N for j in N if i != j)


if __name__ == "__main__":
    with open(sys.argv[2], "w") as f:
        for line in open(sys.argv[1]):
            g, m = line.split()
            N, rng = graph(g), random.Random(g)
            r, found, tries = len(N) - int(m), None, 0
            while found is None and tries < 200000:
                tries += 1
                found = search(N, r, rng)
            assert found is None or (len(found[0]) == r and has_graph(N, *found))
            f.write(json.dumps(dict(g=g, m=int(m), tries=tries, D=found and found[0], V=found and found[1])) + "\n")
            f.flush()
