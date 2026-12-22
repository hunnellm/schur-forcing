"""Corollary cor:tritest(a) for a list of graphs: is there a complex symmetric matrix with graph G and nullity Z(G)?

    python3 groebner.py SINGULAR list.txt out.jsonl

The test needs one Groebner basis for one zero forcing set. The running time depends on the zero forcing set, so several are
tried, each with a time limit. In the output, "unit": true means that 1 is in the ideal, so no such matrix exists."""
import itertools, json, random, subprocess, sys, time


def graph(s):
    n, bits = ord(s[0]) - 63, "".join(format(ord(c) - 63, "06b") for c in s[1:])
    N = {v: set() for v in range(n)}
    for b, (i, j) in zip(bits, ((i, j) for j in range(n) for i in range(j))):
        if b == "1":
            N[i].add(j)
            N[j].add(i)
    return N


def forces(N, B, rng):
    """a chronological list of forces of the color change rule from B, or None if B is not a zero forcing set"""
    blue, F = set(B), []
    while True:
        can = [(u, w) for u in sorted(blue) for w in N[u] - blue if len(N[u] - blue) == 1]
        if not can:
            return F if len(blue) == len(N) else None
        F.append(rng.choice(can))
        blue.add(F[-1][1])


def script(N, B, F, rng):
    parent = {v: v for v in N}

    def root(x):
        while parent[x] != x:
            x = parent[x]
        return x
    E, T = [(i, j) for i in N for j in N[i] if i < j], set()
    forcing = [tuple(sorted(f)) for f in F]
    for a, b in forcing + rng.sample(E, len(E)):
        if root(a) != root(b):
            parent[root(a)] = root(b)
            T.add((a, b))
    assert all(e in T for e in forcing)                     # the forcing edges form a forest (lem:paths)
    free = [e for e in E if e not in T]
    name = {e: "e%d_%d" % e if e in free else "1" for e in E} | {(v, v): "d%d" % v for v in N}

    def entry(i, j):
        return name.get((min(i, j), max(i, j)))
    L = ["ring r=0,(%s),dp;" % ",".join(["i%d_%d" % e for e in free] + ["e%d_%d" % e for e in free] + ["d%d" % v for v in N]),
         "ideal I=%s;" % (",".join("i%d_%d*e%d_%d-1" % (e + e) for e in free) or "0")]
    R = {u for u, _ in F}
    for b in B:                                             # the vector x^(b) of eq:forcevector, then its entries outside R
        L += ["poly x%d=%d;" % (v, v == b) for v in N]
        for u, w in F:
            L.append("x%d=-(%s);" % (w, "+".join("%s*x%d" % (entry(u, j), j) for j in N if j != w and entry(u, j))))
        L += ["I=I,%s;" % "+".join("%s*x%d" % (entry(v, j), j) for j in N if entry(v, j)) for v in N if v not in R]
        L.append("kill %s;" % ",".join("x%d" % v for v in N))
    return "\n".join(L + ["ideal J=slimgb(I);", "print(reduce(1,J));", "quit;"])


def test(singular, g, limits=(3, 3, 3, 3, 10, 10, 10, 30, 30, 60, 120, 300)):
    rng, N = random.Random(g), graph(g)
    sets, z = [], 0
    while not sets:
        z += 1
        sets = [B for B in itertools.combinations(N, z) if forces(N, B, rng) is not None]
    for k, limit in enumerate(limits):
        B = rng.choice(sets)
        code, start = script(N, B, forces(N, B, rng), rng), time.time()
        try:
            out = subprocess.run([singular, "-q"], input=code, capture_output=True, text=True, timeout=limit).stdout.split()
        except subprocess.TimeoutExpired:
            continue
        assert out in (["0"], ["1"]), out
        return dict(g=g, Z=z, unit=out == ["0"], tries=k + 1, seconds=round(time.time() - start, 2), B=B)
    return dict(g=g, Z=z, unit=None, tries=len(limits))


if __name__ == "__main__":
    with open(sys.argv[3], "w") as f:
        for g in open(sys.argv[2]).read().split():
            f.write(json.dumps(test(sys.argv[1], g)) + "\n")
            f.flush()
