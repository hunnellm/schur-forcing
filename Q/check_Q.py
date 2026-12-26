"""Checks the statements about the graph Q in Section sec:beyond of schur.tex: lem:Qloops, prop:Q and thm:Q.

    python3 check_Q.py

It uses the labels v_1, ..., v_11 of the paper and only the Python standard library, and it shares no code with the other programs
in this repository. It takes about 15 seconds."""
import functools, itertools, json, os, random, sys
from fractions import Fraction
from itertools import combinations, permutations, product

G6, n = "JCOf?wytVw?", 11
V = range(1, n + 1)
D = [-1, -1, -1, -1, -1, 1]
MATRIX = [[6, -2, 3, 0, -2, 1, -4, -1, -2, 5, 15],
          [0, 0, 2, 1, 0, -1, -4, 3, -4, 1, 6],
          [-4, 2, 1, 0, 2, 2, -2, 0, -2, 4, -30],
          [2, -2, -1, 1, -2, 1, 4, 3, 2, 9, 3],
          [0, -2, 0, 0, 2, 0, 2, -2, -2, -2, 6],
          [12, -2, 1, 1, -2, 0, 0, 0, 0, 12, -2]]


def check(text, ok):
    print(("ok    " if ok else "FAIL  ") + text, flush=True)
    if not ok:
        sys.exit(1)


def edges(g):
    """edges of a graph6 string, where vertex i is vertex i - 1 of the string"""
    m, bits = ord(g[0]) - 63, [(ord(c) - 63) >> (5 - i) & 1 for c in g[1:] for i in range(6)]
    return m, {(i + 1, j + 1) for (j, i), b in zip(((j, i) for j in range(1, m) for i in range(j)), bits) if b}


E = edges(G6)[1]
N = {v: {a + b - v for a, b in E if v in (a, b)} for v in V}


def adjacent(a, b):
    return b in N[a]


# ---- forcing with a list of rows, each given by its support as a bit mask ----
def mask(S):
    return sum(1 << (v - 1) for v in S)


def final(rows, B):
    change = True
    while change:
        change = False
        for r in rows:
            w = r & ~B
            if w and not w & (w - 1):
                B, change = B | w, True
    return B


def number_at_most(rows, m, d):
    """do some d of the m vertices color every vertex?"""
    return any(final(rows, sum(1 << v for v in S)) == (1 << m) - 1 for S in combinations(range(m), d))


def loop_rows(L):
    return [mask(N[v] | ({v} & L)) for v in V]


def standard_number_at_most(d):
    """the same for the color change rule of Z(Q), where only blue vertices force"""
    for S in combinations(V, d):
        B, change = mask(S), True
        while change:
            change = False
            for v in V:
                w = mask(N[v]) & ~B
                if B >> (v - 1) & 1 and w and not w & (w - 1):
                    B, change = B | w, True
        if B == mask(V):
            return True
    return False


# ---- Schur configurations, seen from one pivot y ----
def statuses(L, y):
    """all ways to choose the statuses sigma(yz) and tau_y(z, t) at y"""
    s = [z for z in sorted(N[y]) if z in L]
    t = [e for e in combinations(sorted(N[y]), 2) if adjacent(*e)]
    for bits in product((0, 1), repeat=len(s) + len(t)):
        yield dict(zip(s, bits)), dict(zip(t, bits[len(s):]))


def neighborhood(L, y, z, sigma, tau):
    """the Schur neighborhood of z through y, from def:schur"""
    S = (N[z] ^ N[y]) - {y, z}
    S |= {t for t in N[z] & N[y] if tau[min(z, t), max(z, t)]}
    return S | ({z} if z not in L or sigma[z] else set())


def one_pivot(L, y, d):
    """do d vertices suffice for every Schur configuration with loop set L, with forces through y only?"""
    return y in L and all(number_at_most(loop_rows(L) + [mask(neighborhood(L, y, z, *st)) for z in N[y]], n, d) for st in statuses(L, y))


def lemma():
    """the three cases of the proof of lem:Qloops, step by step"""
    L = set(V)
    for sigma, tau in statuses(L, 9):
        A = neighborhood(L, 9, 4, sigma, tau)
        B = neighborhood(L, 9, 7, sigma, tau)
        if A - {4} != {1, 3, 5, 7, 8, 10, 11} or B != {1, 2, 4, 5} | ({3} if tau[3, 7] else set()) | ({7} if sigma[7] else set()):
            return False
        near = {v: N[v] | {v} for v in V}
        if tau[3, 7]:
            blue, steps = {1, 2, 4, 7, 10}, [(near[1], 11), (near[2], 5), (B, 3), (near[7], 9), (near[11], 6), (A, 8)]
        elif not sigma[7]:
            blue, steps = {1, 2, 4, 8, 9}, [(B, 5), (near[5], 11), (near[4], 10), (near[8], 6), (near[11], 3), (A, 7)]
        else:
            blue, steps = {1, 2, 4, 6, 8}, [(near[10], 10), (near[8], 5), (B, 7), (near[1], 11), (near[4], 9), (near[6], 3)]
        for row, w in steps:
            if row - blue != {w}:
                return False
            blue = blue | {w}
        if blue != L:
            return False
    return True


# ---- matrices ----
def rank(M):
    M, r = [[Fraction(x) for x in row] for row in M], 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is not None:
            M[r], M[p] = M[p], M[r]
            for i in range(r + 1, len(M)):
                f = M[i][c] / M[r][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
            r += 1
    return r


def gram(D, columns):
    return [[sum(d * a * b for d, a, b in zip(D, u, v)) for v in columns] for u in columns]


def pattern(A):
    return {(i + 1, j + 1) for i, j in combinations(range(len(A)), 2) if A[i][j]}


# ---- the methods of thm:Q for one loop graph, given by rows: bit t of rows[v] says that entry (v, t) is nonzero ----
@functools.lru_cache(None)
def monomials(rows):
    """number of monomials of the determinant of the symmetric matrix with this pattern"""
    found = set()

    def expand(i, used, term):
        if i == len(rows):
            found.add(tuple(sorted(term)))
            return
        for t in range(len(rows)):
            if rows[i] >> t & 1 and not used >> t & 1:
                expand(i + 1, used | 1 << t, term + [(min(i, t), max(i, t))])
    expand(0, 0, [])
    return len(found)


def components(rows, W):
    while W:
        c, x = 0, W & -W
        while x != c:
            c = x
            for v in range(len(rows)):
                if c >> v & 1:
                    x |= rows[v] & W
        yield c
        W &= ~c


def color(rows, B):
    """final coloring with the loop rule and the rule that colors a white component whose determinant is a monomial"""
    everything = (1 << len(rows)) - 1
    while True:
        C = final(rows, B)
        for c in components(rows, everything & ~C):
            W = [v for v in range(len(rows)) if c >> v & 1]
            if monomials(tuple(sum(1 << j for j, t in enumerate(W) if rows[v] >> t & 1) for v in W)) == 1:
                C |= c
        if C == B:
            return B
        B = C


@functools.lru_cache(None)
def method_a(rows, d=5):
    m = len(rows)
    return m <= d or any(color(rows, sum(1 << v for v in S)) == (1 << m) - 1 for S in combinations(range(m), d))


def reduced(rows, U, rng):
    """the loop graphs obtained from the graph with double edges by deciding each double edge, in a random order"""
    m, rest, k = len(rows), [v for v in range(len(rows)) if v not in U], len(U)
    base, double = [0] * len(rest), []
    for a, b in itertools.combinations_with_replacement(range(len(rest)), 2):
        I, J, terms = (*U, rest[a]), (*U, rest[b]), set()
        for p in permutations(range(k + 1)):
            if all(rows[I[i]] >> J[p[i]] & 1 for i in range(k + 1)):
                terms.add(tuple(sorted(tuple(sorted((I[i], J[p[i]]))) for i in range(k + 1))))
        if len(terms) == 1:
            base[a] |= 1 << b
            base[b] |= 1 << a
        elif terms:
            double.append((a, b))
    first, total = [rng.randrange(1 << len(double)) for _ in range(40)], 1 << len(double)
    for s in itertools.chain([total - 1, 0], first, range(total)):
        r = base[:]
        for i, (a, b) in enumerate(double):
            if s >> i & 1:
                r[a] |= 1 << b
                r[b] |= 1 << a
        yield tuple(r)


@functools.lru_cache(None)
def method_c(rows, times):
    """method (a), or at most this many eliminations in a row followed by it"""
    if method_a(rows):
        return True
    if times == 0:
        return False
    m, rng = len(rows), random.Random(1)
    looped = lambda v: rows[v] >> v & 1
    pivots = [(v,) for v in range(m) if looped(v)]
    pivots += [(i, j) for i, j in combinations(range(m), 2) if rows[i] >> j & 1 and not (looped(i) and looped(j))]
    return any(all(method_c(H, times - 1) for H in reduced(rows, U, rng)) for U in pivots)


def inertia_game(rows, q):
    """least number of tokens in the game Z_q of Butler, Grout and Hall, with the loop rule"""
    m, cost = len(rows), {}
    everything = (1 << m) - 1
    for B in sorted(range(1 << m), key=lambda B: -bin(B).count("1")):
        C = final(rows, B)
        if C == everything or C != B:
            cost[B] = 0 if C == everything else cost[C]
            continue
        best, parts = 1 + min(cost[B | 1 << v] for v in range(m) if not B >> v & 1), list(components(rows, everything & ~B))
        for size in range(q + 1, len(parts) + 1):
            for offer in combinations(parts, size):
                worst = 0
                for k in range(1, size + 1):
                    for answer in combinations(offer, k):
                        W = sum(answer)
                        forced = [rows[v] & W for v in range(m) if (B | W) >> v & 1]
                        worst = max(worst, min((cost[B | w] for w in forced if w and not w & (w - 1)), default=99))
                best = min(best, worst)
        cost[B] = best
    return cost[0]


def connected(S):
    S = set(S)
    seen, todo = set(), [min(S)]
    while todo:
        v = todo.pop()
        if v not in seen:
            seen.add(v)
            todo += N[v] & S
    return seen == S


if __name__ == "__main__":
    os.chdir(os.path.dirname(os.path.abspath(__file__)))
    pairs = lambda *c: {tuple(sorted(e)) for e in c}
    cycle = lambda *c: pairs(*zip(c, c[1:] + c[:1]))
    check("Q has the edges that the paper lists", E == pairs(*((11, i) for i in range(1, 7)), (1, 4), (2, 5), (3, 6), (4, 10))
          | cycle(3, 7, 9) | cycle(6, 8, 10) | cycle(1, 7, 2, 10) | cycle(4, 8, 5, 9) and len(E) == 24)
    p = {1: 4, 2: 5, 3: 6, 7: 8, 9: 10, 11: 11}
    p.update({b: a for a, b in p.items()})
    image = lambda F: pairs(*((p[a], p[b]) for a, b in F))
    check("the permutation is an automorphism of Q without the edge v_4 v_10, but not of Q",
          image(E - {(4, 10)}) == E - {(4, 10)} and image(E) != E)
    check("Q is 3-connected and has no twins", all(connected(set(V) - set(S)) for k in range(3) for S in combinations(V, k))
          and all(N[a] - {b} != N[b] - {a} for a, b in combinations(V, 2)))
    check("Z(Q) = 6", standard_number_at_most(6) and not standard_number_at_most(5))
    loop_sets = [set(S) for k in range(n + 1) for S in combinations(V, k)]
    hard = [L for L in loop_sets if not number_at_most(loop_rows(L), n, 5)]
    check("the loop rule needs more than 5 vertices for exactly four loop sets, where every vertex except v_7 and v_10 is looped",
          sorted(sorted(set(V) - L) for L in hard) == [[], [7], [7, 10], [10]])
    check("it needs 6 vertices for each of them, so Zh(Q) = 6", all(number_at_most(loop_rows(L), n, 6) for L in hard))
    check("the three cases of the proof of lem:Qloops", lemma())
    check("with the pivot v_9 alone, 5 vertices are enough for every Schur configuration with one of the four loop sets, so Zh_S(Q) <= 5",
          all(one_pivot(L, 9, 5) for L in hard))
    A = gram(D, list(zip(*MATRIX)))
    check("V^T D V has graph Q, rank 6 and a nonzero diagonal, so M(Q) >= 5",
          pattern(A) == E and rank(A) == 6 and all(A[i][i] for i in range(n)))
    rows = tuple(loop_rows(set(V)))
    check("thm:Q(a), with every vertex looped: more than 5 vertices are needed", not method_a(rows))
    check("thm:Q(b), with every vertex looped: the inertia game with q = 2 needs 6 tokens", inertia_game(rows, 2) == 6)
    check("thm:Q(c), with every vertex looped: one elimination does not give 5", not method_c(rows, 1))
    check("thm:Q(c), with every vertex looped: two eliminations in a row do not give 5", not method_c(rows, 2))
    data = {x["H"]: x for x in map(json.loads, open("neighbors.jsonl"))}
    good, names = True, set()
    for v in V:
        r = lambda x: x - (x > v)
        x = data["Q - v_%d" % v]
        names.add(x["H"])
        good &= edges(x["g"]) == (10, {(r(a), r(b)) for a, b in E if v not in (a, b)})
    for a, b in combinations(V, 2):
        x = data["Q %s v_%d v_%d" % ("-" if (a, b) in E else "+", a, b)]
        names.add(x["H"])
        good &= edges(x["g"]) == (11, E ^ {(a, b)})
    check("neighbors.jsonl lists the 66 graphs Q - v, Q - e and Q + e", good and names == set(data) and len(data) == 66)
    check("thm:Q(d): each of them has an integer matrix V^T D V of nullity at least 5",
          all(pattern(M) == edges(x["g"])[1] and len(M) - rank(M) >= 5 for x in data.values() for M in [gram(x["D"], x["V"])]))
