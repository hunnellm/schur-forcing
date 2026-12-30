"""Check prop:family of schur.tex: the graphs Q'_m, which are m copies of Q' in a row.

    python3 check_family.py

The vertices v_1, v_4, v_11 of each copy except the last are the vertices v_12, v_14, v_16 of the next copy, and Q'_1 = Q'. The program checks

 1. the step in the proof, which is about Q' alone: in every admissible depth-2 configuration of Q', the vertices v_12, v_14, v_16 and five
    others color every vertex, without a force from z through U (or by the loop rule, U empty) for which v_1, v_4 or v_11 is in U + z.
    This is a SAT computation over all loop sets, with ../deep.py. Two controls have to fail: four vertices in place of five, and the
    triangle v_1 v_4 v_10 in place of v_1 v_4 v_11;
 2. for m <= 4, that Q'_m has order 14m + 3 and is 3-connected, that it has a symmetric integer matrix of nullity 5m + 3, and that there is a
    matrix with nonzero entries in the same positions that is not symmetric and has nullity 6m + 3. The diagonal entries are nonzero
    exactly at v_1, ..., v_11 of the copies. The ranks are exact;
 3. for m <= 2, integer matrices of nullity at least 5m + 3 for all graphs Q'_m - v.

It needs networkx and python-sat, and takes a few seconds.
"""
import json, os, random, sys
import networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.dirname(HERE)]
import deep
from check_Q import D, MATRIX, edges
from check_Qprime import G6, SHARED, gram, has_graph, rank, tripartite, tripartite_minus

OUT, IN = (1, 4, 11), (12, 14, 16)


class Without(deep.Deep):
    """depth-k configurations, but only the rows of vertices z through sets U for which U + z does not meet `off`"""
    def __init__(self, G, k, off):
        super().__init__(G, k)
        off, self.rows = set(off), []
        for z in self.V:
            if z not in off:
                self.rows.append((True, {**{t: True for t in G[z]}, z: self.loopvar[z]}))
        for U in deep.connected_sets(G, k):
            pivot = self.minor(U, U)
            if U & off or pivot is False:
                continue
            N = set().union(*(set(G[x]) for x in U)) - U
            for z in N - off:
                sup = {t: True for t in set(G[z]) - N - U}
                for t in N:
                    s = self.minor(U | {z}, U | {t})
                    if s is not False:
                        sup[t] = s
                self.rows.append((pivot, sup))


def chain(m):
    """the order of Q'_m, for each copy the map from the labels 1, ..., 17 to the vertices of Q'_m, and the edges"""
    new, maps = 0, []
    for _ in range(m):
        f = {b: maps[-1][a] for a, b in zip(OUT, IN)} if maps else {}
        for v in range(1, 18):
            if v not in f:
                f[v] = new
                new += 1
        maps.append(f)
    return new, maps, {tuple(sorted((f[a], f[b]))) for f in maps for a, b in edges(G6)[1]}


def main():
    G = nx.Graph(edges(G6)[1])
    ok = lambda text: print('ok ', text, flush=True)
    assert Without(G, 2, OUT).decide(6, fixed=IN)[0] is False
    ok("step in the proof: v_12, v_14, v_16 and five more vertices color Q', without the rows of v_1, v_4, v_11")
    assert Without(G, 2, OUT).decide(5, fixed=IN)[0] is True
    assert Without(G, 2, (1, 4, 10)).decide(6, fixed=IN)[0] is True
    ok('controls: four more vertices are not always enough, and v_1 v_4 v_10 does not work in place of v_1 v_4 v_11')

    A = gram(list(zip(*MATRIX)), D, range(1, 12))
    less = {x['H']: x for x in map(json.loads, open(os.path.join(HERE, 'neighbors.jsonl')))}
    rng = random.Random(1)

    def copy(v, sign):
        """a matrix for Q' - v, or for Q' if v is None"""
        c = rng.choice([1, -1]) * rng.randint(2, 60)
        F, K = A, tripartite(c, sign)
        if v is not None:
            if v <= 11:
                x = less['Q - v_%d' % v]
                F = gram(x['V'], x['D'], [u for u in range(1, 12) if u != v])
            if v > 11 or v in SHARED:
                K = tripartite_minus(c, v)
        S = dict(F)
        for key, x in K.items():
            S[key] = S.get(key, 0) + x
        return S

    def nullity(n, maps, E, v=None, sign=1):
        """add multiples of the matrices of the copies until no entries cancel; the nullity of the sum"""
        rest = [u for u in range(n) if u != v]
        while True:
            S = {}
            for f in maps:
                c = rng.choice([1, -1]) * rng.randint(1, 40)
                for (a, b), x in copy(next((a for a in f if f[a] == v), None), sign).items():
                    S[f[a], f[b]] = S.get((f[a], f[b]), 0) + c * x
            M = [[S.get((a, b), 0) for b in rest] for a in rest]
            if has_graph(M, rest, {e for e in E if v not in e}):
                assert v is not None or {i for i in rest if M[i][i]} == {f[a] for f in maps for a in range(1, 12)}
                assert (M == [list(r) for r in zip(*M)]) == (sign == 1)
                return len(rest) - rank(M)

    for m in range(1, 5):
        n, maps, E = chain(m)
        assert n == 14 * m + 3 and nx.node_connectivity(nx.Graph(E)) == 3
        assert nullity(n, maps, E) == 5 * m + 3 and nullity(n, maps, E, sign=-1) == 6 * m + 3
        ok("Q'_%d: order %d, 3-connected, nullity %d for a symmetric matrix and %d for one that is not" % (m, n, 5 * m + 3, 6 * m + 3))
    for m in (1, 2):
        n, maps, E = chain(m)
        assert all(nullity(n, maps, E, v) >= 5 * m + 3 for v in range(n))
        ok("Q'_%d - v has a matrix of nullity at least %d for every v" % (m, 5 * m + 3))


if __name__ == '__main__':
    main()
