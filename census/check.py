"""Checks the data behind Section sec:census of schur.tex, for the 580 connected graphs of order at most 10 with M < Zh.

    python3 check.py

This checks the integer matrices exactly, builds the 82 configurations again and checks them by brute force, and counts the graphs in
each class of thm:threeclasses. It does not run Singular or the SAT solver; see README.md for those. It takes about a minute."""
import collections, gzip, itertools, json, multiprocessing, os, sys
from fractions import Fraction
import networkx as nx
from everydepth import holds
from groebner import graph
from matrices import has_graph

os.chdir(os.path.dirname(os.path.abspath(__file__)))
FIVE = {"G_0": "HCQebjK", "J_1": "HCQeeXu", "J_2": "HCQeeZe", "K_{3,3,3}": "HFzf~z{", "F": "HEhbtjk"}
E = ["G}iA@?", "GrcmR?", "GzcmR?", "GrsmR?", "GzkmR?", "GzsmR?", "Gz{mR?"]
REAL_COMPLEX, J3 = "ICzvbp}xo", "I?qbdrSZ?"


def check(text, ok):
    print(("ok    " if ok else "FAIL  ") + text, flush=True)
    if not ok:
        sys.exit(1)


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


def nullity(x):
    """nullity of V^T D V, or None if this matrix does not have the graph"""
    N, D, V = graph(x["g"]), x["D"], x["V"]
    return len(N) - rank([[sum(d * a * b for d, a, b in zip(D, u, v)) for v in V] for u in V]) if has_graph(N, D, V) else None


def induced(G, strings):
    """the graphs in strings that are induced subgraphs of G"""
    found = set()
    for s in strings:
        H = nx.from_graph6_bytes(s.encode())
        degrees = sorted(d for _, d in H.degree())
        for W in itertools.combinations(G, len(H)):
            K = G.subgraph(W)
            if sorted(d for _, d in K.degree()) == degrees and nx.is_isomorphic(K, H):
                found.add(s)
                break
    return found


def lines(name):
    with (gzip.open(name, "rt") if name.endswith("gz") else open(name)) as f:
        return {x["g"]: x for x in map(json.loads, f)}


if __name__ == "__main__":
    info = {g: tuple(map(int, v[:3])) for g, *v in map(str.split, open("graphs.txt"))}                    # g -> Z, Zh, M
    zoc = {l.split()[0]: tuple(map(int, l.split()[2:4])) for l in open("oddcycle.txt")}                    # g -> Zh, Zh_oc
    matrices, groebner, depth, every = map(lines, ("matrices.jsonl", "groebner.jsonl", "depth.jsonl", "everydepth.jsonl.gz"))
    G = {g: nx.from_graph6_bytes(g.encode()) for g in info}
    order = collections.Counter(map(len, G.values()))
    check("580 connected graphs with Z = Zh = M + 1, of which 5 have order 9 and 575 have order 10",
          order == {9: 5, 10: 575} and all(map(nx.is_connected, G.values())) and all(z == zh == m + 1 for z, zh, m in info.values()))
    check("the five graphs of order 9 are G_0, J_1, J_2, K_{3,3,3} and F", {g for g in G if len(G[g]) == 9} == set(FIVE.values()))
    with multiprocessing.Pool() as pool:
        check("each graph has an integer matrix of nullity M", set(matrices) == set(info)
              and pool.map(nullity, [matrices[g] for g in info], 20) == [info[g][2] for g in info])
        check("the recorded Groebner bases contain 1 for every graph except " + REAL_COMPLEX, set(groebner) == set(info)
              and all(x["Z"] == info[g][0] and x["unit"] == (g != REAL_COMPLEX) for g, x in groebner.items()))
        check("the 82 configurations of depth n - 1 have forcing number at least Zh", len(every) == 82
              and all(x["Zh"] == info[g][1] for g, x in every.items()) and all(pool.imap_unordered(holds, every.values())))
    kind = {g: (depth[g]["depth"], zoc[g][1] - info[g][2]) for g in info}
    name = {(1, 1): "a", (2, 0): "b", (None, 1): "c"}
    check("each graph is in one of the classes (a), (b), (c), and the graphs in (c) are the 82 graphs above",
          set(kind.values()) == set(name) and {g for g in info if kind[g][0] is None} == set(every))
    cls = {g: name[kind[g]] for g in info}
    inside = {g: induced(G[g], FIVE.values()) for g in info if len(G[g]) == 10}
    table = collections.Counter((cls[g], bool(inside[g])) for g in inside)
    check("order 10: (a) 410 + 75, (b) 5 + 4, (c) 60 + 21",
          table == {("a", 1): 410, ("a", 0): 75, ("b", 1): 5, ("b", 0): 4, ("c", 1): 60, ("c", 0): 21})
    check("order 9: G_0, J_1, J_2 are in (a), K_{3,3,3} is in (b), F is in (c)", "".join(cls[FIVE[x]] for x in FIVE) == "aaabc")
    check("a graph of order 10 is in the same class as each graph of order 9 that it contains",
          all(cls[g] == cls[h] for g in inside for h in inside[g]))
    check("the 75 other graphs in (a) have a vertex of degree 2 with adjacent neighbors",
          all(any(G[g].degree(v) == 2 and G[g].has_edge(*G[g][v]) for v in G[g]) for g in inside if cls[g] == "a" and not inside[g]))
    few = sorted((G[g].number_of_edges(), g) for g in inside if cls[g] == "c")
    check("J_3 has 19 edges, the other graphs of order 10 in (c) have more, and J_3 contains none of the five graphs",
          few[0] == (19, J3) and few[1][0] > 19 and not inside[J3] and cls[REAL_COMPLEX] == "c" and not inside[REAL_COMPLEX])
    check("no graph contains one of the seven graphs of order 8 with Zh < Z", not any(induced(G[g], E) for g in info))
