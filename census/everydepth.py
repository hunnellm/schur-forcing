"""Graphs for which no depth of Schur forcing gives M.

    python3 everydepth.py list.txt out.jsonl workers      list.txt has lines "graph6 Zh"

For each graph this looks for an admissible configuration of depth n - 1 with forcing number Zh. It restricts to an admissible
configuration of every smaller depth (thm:deepsound), so Zh_S^(k) = Zh for every k. For a fixed loop set L, a SAT solver chooses the
statuses of the minors that are neither zero nor a monomial. It starts from the choice used for F in prop:F, where such a minor has
status 0 if it is principal (nu) and 1 otherwise (pi). Every configuration that is found is built again and checked by brute force,
without the solver. The output lists L, the principal minors with status 1 and the other minors with status 0, among those that were free."""
import itertools, json, multiprocessing, sys, time
from pysat.solvers import Glucose4
from groebner import graph


def classify(rows, R, C):
    """0, 1 or 2 if det A[R, C] is zero, a monomial, or has at least two terms; rows[i] is the support of row i.

    Terms of a symmetric determinant do not cancel: a monomial determines its edges, loops and cycles, and reversing a cycle does not
    change the sign. So it is enough to list permutations until two different monomials are found."""
    found = set()

    def matchable(rs, cs):
        match = {}

        def augment(i, seen):
            for j in rows[i] & cs:
                if j not in seen:
                    seen.add(j)
                    if j not in match or augment(match[j], seen):
                        match[j] = i
                        return True
            return False
        return all(augment(i, set()) for i in rs)

    def extend(rs, cs, mono):
        if not rs:
            found.add(tuple(sorted(mono)))
            return
        i = min(rs, key=lambda i: len(rows[i] & cs))
        for j in rows[i] & cs:
            if len(found) < 2 and matchable(rs - {i}, cs - {j}):
                extend(rs - {i}, cs - {j}, mono + [(min(i, j), max(i, j))])
    if matchable(R, C):
        extend(R, C, [])
    return min(len(found), 2)


def closure(rows, B):
    B, changed = set(B), True
    while changed:
        changed = False
        for r in rows:
            if len(r - B) == 1:
                B |= r
                changed = True
    return B


def at_least(rows, n, m):
    """no set of m - 1 vertices colors every vertex"""
    return all(len(closure(rows, B)) < n for B in itertools.combinations(range(n), m - 1))


class Model:
    """the minors and rows for loop set L and pivot sets of size at most k; a status is True, False or the number of a variable"""

    def __init__(self, N, L):
        self.N, self.n, self.base = N, len(N), {v: frozenset(N[v] | ({v} if v in L else set())) for v in N}
        self.status, self.free, self.rows, self.level, self.k = {}, [], [(True, {t: True for t in self.base[v]}) for v in N], None, 0

    def minor(self, R, C):
        key = (R, C) if sorted(R) <= sorted(C) else (C, R)
        if key not in self.status:
            c = classify(self.base, *key)
            if c == 2:
                self.free.append(key)
            self.status[key] = [False, True, len(self.free)][c]
        return self.status[key]

    def deepen(self):
        """add the pivot sets with one more vertex"""
        N, self.k = self.N, self.k + 1
        if self.level is None:
            self.level = {frozenset([v]) for v in N}
        else:
            self.level = {U | {v} for U in self.level for u in U for v in N[u] - U}
        for U in sorted(self.level, key=sorted):
            guard = self.minor(U, U)
            if guard is not False:
                boundary = frozenset().union(*(N[u] for u in U)) - U
                for z in boundary:
                    row = {t: self.minor(U | {z}, U | {t}) for t in boundary}
                    row.update({t: True for t in N[z] - boundary - U})
                    self.rows.append((guard, {t: s for t, s in row.items() if s is not False}))

    def concrete(self, value):
        """the supports, where value(i) is the status of free minor number i"""
        on = lambda s: s if isinstance(s, bool) else value(s)
        return list({frozenset(t for t, s in row.items() if on(s)) for guard, row in self.rows if on(guard)})

    def solve(self, m, seconds):
        """statuses with forcing number at least m, False if there are none, None if the time runs out"""
        start, V, top = time.time(), range(self.n), len(self.free)
        with Glucose4() as solver:
            solver.set_phases([-i - 1 if R == C else i + 1 for i, (R, C) in enumerate(self.free)])
            while time.time() - start < seconds:
                if not solver.solve():
                    return False
                model = solver.get_model()
                values = {i + 1: i < len(model) and model[i] > 0 for i in range(len(self.free))}
                for i in range(len(model), len(self.free)):        # variables that the solver has not seen
                    values[i + 1] = self.free[i][0] != self.free[i][1]
                rows = self.concrete(values.get)
                bad = (B for B in itertools.combinations(V, m - 1) if len(closure(rows, B)) == self.n)
                cuts = list(itertools.islice(bad, 4))
                if not cuts:
                    return values
                for B in cuts:                                     # some nonempty set of white vertices is never entered from B
                    white = {v: top + i + 1 for i, v in enumerate(v for v in V if v not in B)}
                    top += len(white)
                    solver.add_clause(list(white.values()))
                    for guard, row in self.rows:
                        q = {}
                        for t in row:
                            if t in white:
                                if row[t] is True:
                                    q[t] = white[t]
                                else:
                                    top += 1
                                    q[t] = top
                                    solver.add_clause([-top, white[t]])
                                    solver.add_clause([-top, row[t]])
                        for t in q:
                            clause = [-white[t]] + [q[u] for u in q if u != t]
                            clause += [-s for s in (guard, row[t]) if s is not True]
                            solver.add_clause(clause)
        return None


def holds(x):
    """rebuild the configuration in a line of the output, and check by brute force that its forcing number is at least Zh"""
    N = graph(x["g"])
    n, model = len(N), Model(N, set(x["L"]))
    for _ in range(n - 1):
        model.deepen()
    nu, pi = {frozenset(R) for R in x["nu"]}, {frozenset((frozenset(R), frozenset(C))) for R, C in x["pi"]}
    value = [R in nu if R == C else frozenset((R, C)) not in pi for R, C in model.free]
    return at_least(model.concrete(lambda i: value[i - 1]), n, x["Zh"])


def run(job):
    g, zh = job
    N, start, late = graph(g), time.time(), 0
    n = len(N)
    for size in range(n, -1, -1):
        for L in map(set, itertools.combinations(range(n), size)):
            model = Model(N, L)
            if not at_least(model.concrete(None), n, zh):
                continue
            answer = {}
            while model.k < n - 1 and answer not in (None, False):
                model.deepen()
                if model.k in (1, 2, 3, n - 1):
                    answer = model.solve(zh, 300)
            late += answer is None
            if answer not in (None, False):
                free = [(R, C, answer[i + 1]) for i, (R, C) in enumerate(model.free)]
                nu = [sorted(R) for R, C, s in free if R == C and s]
                pi = [[sorted(R), sorted(C)] for R, C, s in free if R != C and not s]
                x = dict(g=g, Zh=zh, L=sorted(L), nu=nu, pi=pi, seconds=round(time.time() - start, 1))
                assert holds(x)
                return x
    return dict(g=g, Zh=zh, L=None, late=late, seconds=round(time.time() - start, 1))


if __name__ == "__main__":
    jobs = [(l.split()[0], int(l.split()[1])) for l in open(sys.argv[1])]
    with multiprocessing.Pool(int(sys.argv[3])) as pool, open(sys.argv[2], "w") as f:
        for x in pool.imap_unordered(run, jobs):
            f.write(json.dumps(x) + "\n")
            f.flush()
