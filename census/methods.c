/* methods.c -- the methods (a), (b) and (c) of Theorem thm:Q in schur.tex, one loop set at a time.

   gcc -O2 -o methods methods.c
   ./methods 1 < LIST      the loop rule, or one elimination followed by the loop rule (Corollary cor:sieve)
   ./methods 2 < LIST      the methods (a), (b) and (c): monomial components, the inertia game, and up to two eliminations
   ./methods 2 0,1,4 < LIST      the same, only for the loop set in which 0, 1 and 4 are looped

   Each line of LIST is a graph6 string and a number d. A loop set L is settled if one of the methods shows that every symmetric
   matrix with this graph and loop set has nullity at most d. The output is the graph6 string, d, the number of loop sets that
   are not settled, and one of them as a list of looped vertices (graph6 labels), or - if there is none. With mode 2 the program
   stops at the first loop set that is not settled and prints >=1, because the methods then do not give M <= d.

   A loop graph is stored by rows, where bit t of row v says that the entry (v,t) is nonzero. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 17
typedef uint32_t set;
typedef struct { int n; set a[MAXN], u[MAXN]; } loopgraph;      /* a: nonzero entries, u: undecided entries (double edges) */

static int d, mode, nseed[MAXN + 1];
static set *seed[MAXN + 1];                                     /* seed[m]: all subsets of size d of {0,...,m-1} */
static int size(set x) { return __builtin_popcount(x); }
static int low(set x) { return __builtin_ctz(x); }

static void make_seeds(int n) {
    for (int m = 0; m <= MAXN; m++) {
        free(seed[m]); seed[m] = NULL; nseed[m] = 0;
        if (m <= d || m > n) continue;
        for (int pass = 0; pass < 2; pass++) {
            nseed[m] = 0;
            for (set B = 0; B < (1u << m); B++) if (size(B) == d) { if (pass) seed[m][nseed[m]] = B; nseed[m]++; }
            if (!pass) seed[m] = malloc(nseed[m] * sizeof(set));
        }
    }
}

/* number of monomials of the determinant of the symmetric matrix on the vertex set W, counted up to 2. A monomial corresponds to
   a spanning subgraph of W whose components are loops, edges and cycles. */
static int monomials(const set *a, set W);
static int cycles(const set *a, set W, int first, int start, int v, set rest, int len) {
    int c = 0;                                                  /* paths start-...-v; close to a cycle, with second < last vertex */
    if (len >= 3 && (a[v] >> start & 1) && first < v) c += monomials(a, rest);
    for (set s = a[v] & rest; s && c < 2; s &= s - 1) { int w = low(s); c += cycles(a, W, len == 1 ? w : first, start, w, rest & ~(1u << w), len + 1); }
    return c;
}
static int monomials(const set *a, set W) {
    if (!W) return 1;
    int v = low(W), c = 0; set rest = W & ~(1u << v);
    if (a[v] >> v & 1) c += monomials(a, rest);
    for (set s = a[v] & rest; s && c < 2; s &= s - 1) c += monomials(a, rest & ~(1u << low(s)));
    if (c < 2) c += cycles(a, W, -1, v, v, rest, 1);
    return c > 2 ? 2 : c;
}

/* final coloring from B with the loop rule, where a row with an undecided white entry is not used, and, if comp is set, with the
   rule that colors a white component whose determinant is a monomial */
static set final(const loopgraph *H, set B, int comp) {
    set all = (1u << H->n) - 1;
    for (;;) {
        int change = 0;
        for (int v = 0; v < H->n; v++) {
            set w = H->a[v] & ~B;
            if (w && !(w & (w - 1)) && !(H->u[v] & ~B)) { B |= w; change = 1; }
        }
        if (change) continue;
        if (B == all || !comp) return B;
        for (set W = all & ~B; W; ) {
            set c = W & -W, x;
            for (;;) { x = c; for (set s = c; s; s &= s - 1) x |= H->a[low(s)] & W; if (x == c) break; c = x; }
            if (monomials(H->a, c) == 1) { B |= c; change = 1; }
            W &= ~c;
        }
        if (!change) return B;
    }
}

/* is there a set of size d that colors every vertex? If not, *stuck is the largest final coloring. */
static int forces(const loopgraph *H, int comp, set *stuck) {
    int m = H->n, best = -1; set all = (1u << m) - 1;
    if (m <= d) return 1;
    for (int i = 0; i < nseed[m]; i++) {
        set B = seed[m][i], C = final(H, B, comp);
        if (C == all) { memmove(seed[m] + 1, seed[m], i * sizeof(set)); seed[m][0] = B; return 1; }
        if (size(C) > best) { best = size(C); *stuck = C; }
    }
    return 0;
}

/* The loop graph H / U, with undecided entries: an entry of A / A[U] is det A[U+z, U+t] / det A[U], and it is zero, nonzero or
   undecided if the minor has no monomial, one monomial, or more than one. U = {i} with i looped (j = -1), or U = {i,j} is an
   edge with i unlooped. */
static loopgraph eliminate(const loopgraph *H, int i, int j) {
    loopgraph K; int v[MAXN], m = 0; const set *a = H->a;
    memset(&K, 0, sizeof K);
    for (int x = 0; x < H->n; x++) if (x != i && x != j) v[m++] = x;
    K.n = m;
    for (int p = 0; p < m; p++) for (int q = p; q < m; q++) {
        int z = v[p], t = v[q], c;
        int zi = a[z] >> i & 1, it = a[i] >> t & 1, zt = a[z] >> t & 1;
        if (j < 0) c = zt + (zi && it);
        else {
            int zj = a[z] >> j & 1, jt = a[j] >> t & 1, jj = a[j] >> j & 1, x = jt && zi, y = it && zj;
            c = zt + (z == t ? x : x + y) + (jj && it && zi);
        }
        if (c == 1) { K.a[p] |= 1u << q; K.a[q] |= 1u << p; }
        if (c > 1) { K.u[p] |= 1u << q; K.u[q] |= 1u << p; }
    }
    return K;
}

static int eliminations(const loopgraph *H, int depth, int comp);

/* does every way to decide the entries of K give nullity at most d, by the coloring rules or by at most depth more eliminations? */
static int every(const loopgraph *K, int depth, int comp) {
    set stuck = 0; int p = -1, q = -1, fewest = 99, left = 0;
    for (int v = 0; v < K->n; v++) left |= K->u[v] != 0;
    if (forces(K, 0, &stuck)) return 1;
    if (!left) return (comp && forces(K, 1, &stuck)) || (depth > 0 && eliminations(K, depth, comp));
    for (int v = 0; v < K->n; v++) {                            /* branch on an entry of a row that is close to a force */
        set x = K->u[v] & ~stuck; int c = size((K->a[v] | K->u[v]) & ~stuck);
        if (x && c < fewest) { fewest = c; p = v; q = low(x); }
    }
    if (p < 0) for (int v = 0; v < K->n && p < 0; v++) if (K->u[v]) { p = v; q = low(K->u[v]); }
    for (int value = 0; value < 2; value++) {
        loopgraph H = *K;
        H.u[p] &= ~(1u << q); H.u[q] &= ~(1u << p);
        if (value) { H.a[p] |= 1u << q; H.a[q] |= 1u << p; }
        if (!every(&H, depth, comp)) return 0;
    }
    return 1;
}
static int eliminations(const loopgraph *H, int depth, int comp) {
    for (int i = 0; i < H->n; i++) if (H->a[i] >> i & 1) { loopgraph K = eliminate(H, i, -1); if (every(&K, depth - 1, comp)) return 1; }
    for (int i = 0; i < H->n; i++) if (!(H->a[i] >> i & 1))
        for (set s = H->a[i]; s; s &= s - 1) {
            int j = low(s);
            if (!(H->a[j] >> j & 1) && j < i) continue;         /* both unlooped: the same U was tried already */
            loopgraph K = eliminate(H, i, j); if (every(&K, depth - 1, comp)) return 1;
        }
    return 0;
}

/* The inertia game Z_q of Butler, Grout and Hall, with the loop rule: the number of tokens that are enough to color every vertex.
   The player may pay one token to color a vertex, use the loop rule for free, or offer at least q+1 white components to an
   oracle, who gives back a nonempty subset, and then use one force in the graph induced by it and the blue vertices. */
static int inertia(const loopgraph *H, int q) {
    int n = H->n; set all = (1u << n) - 1; static signed char cost[1 << MAXN];
    for (int k = n; k >= 0; k--) for (set B = 0; B <= all; B++) if (size(B) == k) {
        set F = final(H, B, 0), comp[MAXN]; int nc = 0;
        if (F != B || B == all) { cost[B] = F == all ? 0 : cost[F]; continue; }
        int best = 99;
        for (set s = all & ~B; s; s &= s - 1) { int c = 1 + cost[B | (s & -s)]; if (c < best) best = c; }
        for (set W = all & ~B; W; W &= ~comp[nc], nc++) {
            set c = W & -W, x;
            for (;;) { x = c; for (set s = c; s; s &= s - 1) x |= H->a[low(s)] & W; if (x == c) break; c = x; }
            comp[nc] = c;
        }
        if (nc > q) {
            signed char after[1 << MAXN];                       /* after[O]: cost when the oracle gives back O */
            for (int O = 1; O < 1 << nc; O++) {
                set W = 0; after[O] = 99;
                for (int c = 0; c < nc; c++) if (O >> c & 1) W |= comp[c];
                for (set s = B | W; s; s &= s - 1) { set w = H->a[low(s)] & W; if (w && !(w & (w - 1)) && cost[B | w] < after[O]) after[O] = cost[B | w]; }
            }
            for (int S = 1; S < 1 << nc; S++) if (size(S) > q) {
                int worst = 0;
                for (int O = S; O; O = (O - 1) & S) if (after[O] > worst) worst = after[O];
                if (worst < best) best = worst;
            }
        }
        cost[B] = best;
    }
    return cost[0];
}

static int settled(const loopgraph *H) {
    set stuck;
    if (forces(H, 0, &stuck)) return 1;
    if (mode == 1) return eliminations(H, 1, 0);
    return forces(H, 1, &stuck) || inertia(H, (H->n - d - 1) / 2) <= d || eliminations(H, 1, 1) || eliminations(H, 2, 1);
}

int main(int argc, char **argv) {
    char g[256];
    mode = argc > 1 ? atoi(argv[1]) : 0;
    if (mode != 1 && mode != 2) { fprintf(stderr, "usage: methods 1|2 [LOOPS] < LIST\n"); return 2; }
    set only = 0;                                               /* the one loop set to look at, if it is given */
    if (argc > 2) for (char *p = strtok(argv[2], ","); p; p = strtok(NULL, ",")) only |= 1u << atoi(p);
    while (scanf("%255s %d", g, &d) == 2) {
        loopgraph G; int open = 0, k = 0; set example = 0;
        memset(&G, 0, sizeof G); G.n = g[0] - 63;
        if (G.n < 1 || G.n > MAXN) { fprintf(stderr, "%s: order not supported\n", g); return 2; }
        for (int j = 1; j < G.n; j++) for (int i = 0; i < j; i++, k++)
            if ((g[1 + k / 6] - 63) >> (5 - k % 6) & 1) { G.a[i] |= 1u << j; G.a[j] |= 1u << i; }
        make_seeds(G.n);
        for (set L = 0; L < 1u << G.n && !(mode == 2 && open); L++) {
            set M = (1u << G.n) - 1 - L; loopgraph H = G;       /* start with every vertex looped */
            if (argc > 2 && M != only) continue;
            for (int v = 0; v < G.n; v++) if (M >> v & 1) H.a[v] |= 1u << v;
            if (!settled(&H)) { if (!open) example = M; open++; }
        }
        printf("%s %d %s%d ", g, d, mode == 2 && open ? ">=" : "", open);
        if (!open) printf("-");
        for (int v = 0, c = 0; open && v < G.n; v++) if (example >> v & 1) printf(c++ ? ",%d" : "%d", v);
        printf("\n"); fflush(stdout);
    }
    return 0;
}
