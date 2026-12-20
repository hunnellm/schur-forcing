"""Forcing number of the generic configuration (all vertices looped, every minor that is not the zero
polynomial has status 1) at depth k, for connected pivot sets (deep.py rows).  This configuration is
realized by every matrix outside a proper algebraic subset, so no admissibility test can exclude it.
Usage: python3 generic.py graph6 kmax"""
import sys, itertools, time, networkx as nx
from deep import Deep
g6, kmax = sys.argv[1], int(sys.argv[2])
G = nx.from_graph6_bytes(g6.encode()); V = set(G)
for k in range(1, kmax + 1):
    t0 = time.time()
    D = Deep(G, k, fixed_loops=set(G))
    model = [x for x in range(1, D.nv + 1)]          # every variable true: all free statuses 1
    rows = D.concrete_rows(model)
    z = next(b for b in range(len(G) + 1)
             if any(D.closure(rows, set(B)) >= V for B in itertools.combinations(sorted(G), b)))
    print(g6, 'depth', k, 'generic forcing number', z, 'rows', len(rows), '%.0fs' % (time.time() - t0), flush=True)
