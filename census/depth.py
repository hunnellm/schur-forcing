"""Least depth at which Schur forcing reaches M, for graphs with M = Zh - 1.

    python3 depth.py list.txt out.jsonl kmax workers      list.txt has lines "graph6 Zh"

For k = 1, 2, ..., kmax the SAT solver of deep.py decides whether some admissible depth-k configuration has forcing number at least
Zh. If not, then Zh_S^(k) = Zh - 1 = M and the search stops. The minors are classified here from one expansion with every vertex
looped: the polynomial for a smaller loop set is what remains after the terms with an unlooped diagonal entry are removed."""
import itertools, json, multiprocessing, os, sys, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))      # for deep.py
import networkx as nx
import deep


class Deep(deep.Deep):
    def expand(self, R, C):
        polys = {0: {(0, ()): 1}}                           # used columns -> {(diagonal mask, off-diagonal multiset): coefficient}
        for i in R:
            new = {}
            for mask, P in polys.items():
                for c, j in enumerate(C):
                    if mask >> c & 1 or not (i == j or self.G.has_edge(i, j)):
                        continue
                    sign = -1 if bin(mask >> (c + 1)).count("1") % 2 else 1
                    Q = new.setdefault(mask | 1 << c, {})
                    for (d, m), k in P.items():
                        t = (d | 1 << i, m) if i == j else (d, tuple(sorted(m + ((min(i, j), max(i, j)),))))
                        Q[t] = Q.get(t, 0) + sign * k
            polys = new
        return [d for (d, _), k in polys.get((1 << len(C)) - 1, {}).items() if k]

    def minor(self, R, C):
        R, C = frozenset(R), frozenset(C)
        key = frozenset([(R, C), (C, R)])
        if key in self.minvar:
            return self.minvar[key]
        terms, D, classes = self.expand(sorted(R), sorted(C)), sorted(R & C), {}
        for pattern in itertools.product((0, 1), repeat=len(D)):
            L = sum(1 << d for d, p in zip(D, pattern) if p)
            count = sum(1 for t in terms if not t & ~L)
            classes[pattern] = count if count < 2 else None
        values = set(classes.values())
        if values == {0}:
            literal = False
        elif values == {1}:
            literal = True
        else:
            literal = self.new()
            for pattern, c in classes.items():
                if c is not None:
                    loops = [-self.loopvar[d] if p else self.loopvar[d] for d, p in zip(D, pattern)]
                    self.clauses.append(loops + [literal if c == 1 else -literal])
        self.minvar[key] = literal
        return literal


def run(job):
    g, zh, kmax = job
    G, start = nx.from_graph6_bytes(g.encode()), time.time()
    for k in range(1, kmax + 1):
        if not Deep(G, k).decide(zh)[0]:
            return dict(g=g, Zh=zh, depth=k, seconds=round(time.time() - start, 2))
    return dict(g=g, Zh=zh, depth=None, kmax=kmax, seconds=round(time.time() - start, 2))


if __name__ == "__main__":
    jobs = [(l.split()[0], int(l.split()[1]), int(sys.argv[3])) for l in open(sys.argv[1])]
    with multiprocessing.Pool(int(sys.argv[4])) as pool, open(sys.argv[2], "w") as f:
        for x in pool.imap_unordered(run, jobs):
            f.write(json.dumps(x) + "\n")
            f.flush()
