"""
zhat_schur.py -- the Schur forcing part of zhat_sage.py (hunnellm/enhanced-zf), unchanged.

Copied from zhat_sage.py: input handling, Z, Zhat and the depth-k Schur forcing section
(ZhatS). The lower bounds, the pivot game, the 2-separation formula and the table lookup are
left out. Works in plain Python or in Sage.

    import zhat_schur as zs
    zs.ZhatS("HEhbtjk", depth=1)          # graph6 string, networkx graph or Sage graph
    zs.ZhatS(G, depth=2, backend="python")

The C backend compiles hyb.c (kept in the same folder) on first use.
"""
import itertools, json, os, subprocess, sys, tempfile, hashlib
from fractions import Fraction
from functools import lru_cache

try:
    import sage.all as _sage                       # noqa: F401
    from sage.graphs.graph import Graph as _SageGraph
    _SAGE = True
except Exception:
    _SAGE = False

def _bits(x): return bin(x).count("1")

# =====================================================================================
#  input handling
# =====================================================================================
def _adj(G):
    """-> (n, [neighbor sets]) with vertices relabeled 0..n-1.  Accepts Sage / networkx / graph6."""
    if isinstance(G, str):
        return _from_g6(G)
    if hasattr(G, "graph6_string") and hasattr(G, "vertices"):          # Sage
        V = list(G.vertices(sort=False)); edges = G.edges(labels=False, sort=False)
    else:                                                               # networkx
        V = list(G.nodes()); edges = G.edges()
    idx = {v: i for i, v in enumerate(V)}
    nb = [set() for _ in V]
    for a, b in edges:
        if a != b: nb[idx[a]].add(idx[b]); nb[idx[b]].add(idx[a])
    return len(V), nb

def _from_g6(s):
    s = s.strip(); n = ord(s[0]) - 63; nb = [set() for _ in range(n)]
    bits = []
    for ch in s[1:]:
        x = ord(ch) - 63
        bits.extend((x >> i) & 1 for i in range(5, -1, -1))
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]: nb[i].add(j); nb[j].add(i)
            k += 1
    return n, nb

def _to_g6(n, nb):
    bits = [1 if j in nb[i] else 0 for j in range(1, n) for i in range(j)]
    while len(bits) % 6: bits.append(0)
    out = chr(63 + n)
    for k in range(0, len(bits), 6):
        v = 0
        for b in bits[k:k + 6]: v = 2 * v + b
        out += chr(63 + v)
    return out

def _key(n, nb): return (n, tuple(tuple(sorted(s)) for s in nb))

def _induced(n, nb, S):
    S = sorted(S); ix = {v: i for i, v in enumerate(S)}
    return len(S), [{ix[w] for w in nb[v] if w in ix} for v in S]

def _components(n, nb, S=None):
    S = set(range(n)) if S is None else set(S); out = []
    while S:
        st = [S.pop()]; C = set(st)
        while st:
            u = st.pop()
            for w in nb[u]:
                if w in S: S.discard(w); C.add(w); st.append(w)
        out.append(C)
    return out


# =====================================================================================
#  standard and loop zero forcing
# =====================================================================================
def _zf_closure(nb, S):
    S = set(S); ch = True
    while ch:
        ch = False
        for u in list(S):
            w = nb[u] - S
            if len(w) == 1: S |= w; ch = True
    return S

def _Z_conn(n, nb):
    for k in range(n + 1):
        for B in itertools.combinations(range(n), k):
            if len(_zf_closure(nb, B)) == n: return k

def _loop_le(n, nb, L, k):
    if k >= n: return True
    if k < 0: return False
    hood = [nb[u] | ({u} if u in L else set()) for u in range(n)]
    for B in itertools.combinations(range(n), k):
        S = set(B); ch = True
        while ch:
            ch = False
            for h in hood:
                w = h - S
                if len(w) == 1: S |= w; ch = True
        if len(S) == n: return True
    return False

def _Zhat_conn(n, nb):
    best = 0
    for r in range(n + 1):
        for L in itertools.combinations(range(n), r):
            L = set(L)
            while not _loop_le(n, nb, L, best): best += 1
    return best

def _sum_components(f, n, nb, *a):
    return sum(f(*_induced(n, nb, C), *a) for C in _components(n, nb))

def Z(G):
    """Standard zero forcing number."""
    n, nb = _adj(G); return _sum_components(_Z_conn, n, nb)

def Zhat(G):
    """Enhanced (loop) zero forcing number."""
    n, nb = _adj(G); return _sum_components(_Zhat_conn, n, nb)

# =====================================================================================
#  depth-k Schur forcing  (port of the project's hyb.c, readable Python)
# =====================================================================================
#  For a loop set L, A[U] nonsingular with U a connected set of looped vertices (|U| <= k),
#  and z in N(U)-U, the Schur row rho_{U,z} has entries: 0 on U; status nu(U+z) at z;
#  status pi(U;z,t) at t in N(U)-U-z; a_zt elsewhere.  A seed forces with ordinary rows
#  and every available Schur row: a row with exactly one white column carrying a nonzero
#  entry colors that column.  Statuses are decided lazily by the adversary.
#  Optional extra rules (hyb.c): oddcycle -- a white component that is an induced odd cycle
#  with no loops is colored; uniquecover -- a white component whose spanning covers by loops,
#  edges and cycles are unique (so det A[C] is a nonzero monomial) is colored.
class _Deep:
    def __init__(self, n, nb, k, oc, uc, anyU):
        self.n, self.k, self.oc, self.uc, self.anyU = n, k, oc, uc, anyU
        self.adj = [sum(1 << w for w in nb[u]) for u in range(n)]
        self.full = (1 << n) - 1
        self._seeds = {}
    def seeds(self, r):
        if r not in self._seeds:
            self._seeds[r] = [sum(1 << i for i in c) for c in itertools.combinations(range(self.n), r)]
        return self._seeds[r]
    def nbrs(self, S):
        m = 0
        for u in range(self.n):
            if S >> u & 1: m |= self.adj[u]
        return m & ~S
    # ---- unique cover / odd cycle ------------------------------------------------
    def isoddcycle(self, C):
        k = _bits(C)
        if k < 3 or not k & 1 or C & self.L: return False
        return all(_bits(self.adj[u] & C) == 2 for u in range(self.n) if C >> u & 1)
    def ccount(self, W):
        if W == 0: return 1
        if W in self._cc: return self._cc[W]
        adj, L, n = self.adj, self.L, self.n
        u = (W & -W).bit_length() - 1; r = 0
        if L >> u & 1: r += self.ccount(W & ~(1 << u))
        for v in range(n):
            if r >= 2: break
            if (adj[u] & W) >> v & 1: r += self.ccount(W & ~(1 << u) & ~(1 << v))
        if r < 2: r += self._cycles(u, W)
        r = min(r, 2); self._cc[W] = r; return r
    def _cycles(self, start, W):
        adj = self.adj; n = self.n; acc = [0]
        def dfs(last, path, length, second):
            if acc[0] >= 2: return
            for v in range(n):
                if not ((W >> v & 1) and (adj[last] >> v & 1)): continue
                if v == start and length >= 3 and last > second:
                    acc[0] += self.ccount(W & ~path)
                    if acc[0] >= 2: return
                    continue
                if path >> v & 1: continue
                if v < start: continue
                dfs(v, path | 1 << v, length + 1, v if length == 1 else second)
        dfs(start, 1 << start, 1, -1)
        return acc[0]
    def ucfire(self, S):
        Wt = self.full & ~S; T = S; adj = self.adj
        while Wt:
            C = Wt & -Wt
            while True:
                o = C
                for u in range(self.n):
                    if C >> u & 1: C |= adj[u] & Wt
                if C == o: break
            Wt &= ~C
            if (self.oc and self.isoddcycle(C)) or (self.uc and self.ccount(C) == 1): T |= C
        return T
    # ---- plain loop closure (with the optional rules) ----------------------------
    def lclose(self, S, rules=True):
        adj, L, full = self.adj, self.L, self.full; ch = True
        while ch and S != full:
            ch = False
            for u in range(self.n):
                w = (adj[u] | ((L >> u & 1) << u)) & ~S
                if w and not w & (w - 1): S |= w; ch = True
            if not ch and S != full and rules and (self.oc or self.uc):
                T = self.ucfire(S)
                if T != S: S = T; ch = True
        return S
    # ---- statuses and rows -------------------------------------------------------
    def build(self):
        n, L, adj, full = self.n, self.L, self.adj, self.full
        self.NS = 0; nucache = {}
        def nu(W):
            c = _bits(W)
            if c == 1: return -1 if L & W else -3
            if c == 2 and W & ~L: return -1
            if W not in nucache: nucache[W] = self.NS; self.NS += 1
            return nucache[W]
        allowed = full if self.anyU else L
        sets = [1 << u for u in range(n) if allowed >> u & 1] if self.k > 0 else []
        lo = 0
        for _ in range(self.k - 1):
            hi = len(sets); seen = set()
            for i in range(lo, hi):
                ext = self.nbrs(sets[i]) & allowed
                for u in range(n):
                    if ext >> u & 1:
                        W = sets[i] | 1 << u
                        if W not in seen: seen.add(W); sets.append(W)
            lo = hi
        rows = []     # (U, nuU, Dm, cols[(vertex, status)])
        for z in range(n): rows.append((0, -1, adj[z] | ((L >> z & 1) << z), []))
        for U in sets:
            nuU = nu(U); NU = self.nbrs(U)
            if nuU == -3: continue
            pi = {}
            for z in range(n):
                if not NU >> z & 1: continue
                Dm = adj[z] & ~NU & ~U; cols = []
                s = nu(U | 1 << z)
                if s == -1: Dm |= 1 << z
                elif s >= 0: cols.append((z, s))
                for t in range(n):
                    if NU >> t & 1 and t != z:
                        if _bits(U) == 1 and not adj[z] >> t & 1: Dm |= 1 << t; continue
                        key = (min(z, t), max(z, t))
                        if key not in pi: pi[key] = self.NS; self.NS += 1
                        cols.append((t, pi[key]))
                rows.append((U, nuU, Dm, cols))
        self.rows = rows
    def val(self, code, a):
        return 1 if code == -1 else 0 if code == -3 else a[code]
    def closeS(self, S, a):
        full = self.full; ch = True
        while ch and S != full:
            ch = False
            for U, nuU, Dm, cols in self.rows:
                if nuU != -1 and self.val(nuU, a) != 1: continue
                W = full & ~S & ~U
                nz = Dm & W; cnt = _bits(nz); und = 0; tgt = nz
                if cnt > 1: continue
                for (c, s) in cols:
                    if cnt > 1: break
                    if W >> c & 1:
                        v = a[s]
                        if v == 1: cnt += 1; tgt = 1 << c
                        elif v == -1: und += 1
                if cnt == 1 and not und: S |= tgt; ch = True
            if not ch and S != full and (self.oc or self.uc):
                T = self.ucfire(S)
                if T != S: S = T; ch = True
        return S
    def works(self, S, a):
        S = self.closeS(S, a)
        if S == self.full: return True
        br = -1
        for U, nuU, Dm, cols in self.rows:
            W = self.full & ~S & ~U; cnt = _bits(Dm & W); firstund = -1
            if cnt > 1: continue
            for (c, s) in cols:
                if W >> c & 1:
                    v = a[s]
                    if v == 1: cnt += 1
                    elif v == -1 and firstund < 0: firstund = s
            if cnt > 1: continue
            if nuU >= 0 and a[nuU] == -1:
                if cnt == 1 or firstund >= 0: br = nuU; break
                continue
            if nuU >= 0 and a[nuU] == 0: continue
            if firstund >= 0: br = firstund; break
        if br < 0: return False
        self.Q.add(br)
        a[br] = 1; ok = self.works(S, a)
        if ok: a[br] = 0; ok = self.works(S, a)
        a[br] = -1; return ok
    def covered(self, k, a):
        q = set()
        for S in self.seeds(k):
            self.Q = set()
            if self.works(S, a): return True
            q |= self.Q
        e = next((s for s in sorted(q) if a[s] == -1), None)
        if e is None: return False
        a[e] = 1; ok = self.covered(k, a)
        if ok: a[e] = 0; ok = self.covered(k, a)
        a[e] = -1; return ok
    def le(self, k):
        """is the depth-k forcing number of (G, L) <= k ?"""
        if k >= self.n: return True
        self._cc = {}
        for S in self.seeds(k):
            if self.lclose(S) == self.full: return True
        self.build()
        return self.covered(k, [-1] * self.NS)
    def value(self):
        best = 0
        for L in range(1 << self.n):
            self.L = L
            while not self.le(best): best += 1
        return best

def _deep_py(n, nb, k, oc, uc, anyU):
    if n == 0: return 0
    return _Deep(n, nb, k, oc, uc, anyU).value()

# ---- optional compiled backend ----------------------------------------------------
_CBIN = {}
def _find_c_source():
    dirs = [os.environ.get("ZHAT_C_DIR", ""), os.getcwd()]
    try: dirs.append(os.path.dirname(os.path.abspath(__file__)))
    except NameError: pass
    for d in dirs:
        if d and os.path.exists(os.path.join(d, "hyb.c")): return os.path.join(d, "hyb.c")
    return None

def c_backend():
    """Path of the compiled hyb binary (compiled on first use), or None."""
    if "bin" in _CBIN: return _CBIN["bin"]
    path = None
    src = _find_c_source()
    if src:
        h = hashlib.md5(open(src, "rb").read()).hexdigest()[:10]
        out = os.path.join(tempfile.gettempdir(), "zhat_hyb_" + h)
        if not os.path.exists(out):
            try: subprocess.run(["gcc", "-O2", "-o", out, src], check=True, capture_output=True)
            except Exception: out = None
        path = out
    _CBIN["bin"] = path
    return path

def _deep_c(n, nb, k, oc, uc, anyU):
    binp = c_backend()
    env = dict(os.environ)
    for name in ("UC", "OC", "ANYU", "FREE", "NOTAU"): env.pop(name, None)
    if oc: env["OC"] = "1"
    if uc: env["UC"] = "1"
    if anyU: env["ANYU"] = "1"
    r = subprocess.run([binp, str(k), "nocut"], input=_to_g6(n, nb) + "\n", env=env,
                       capture_output=True, text=True, check=True)
    return int(r.stdout.split()[3])

def _deep_conn(n, nb, k, oc, uc, anyU, backend):
    if n <= 1: return n
    use_c = backend == "c" or (backend == "auto" and n >= 7 and c_backend() is not None)
    if use_c:
        if c_backend() is None: raise RuntimeError("C backend requested but hyb.c / gcc not found")
        if n <= 16: return _deep_c(n, nb, k, oc, uc, anyU)
    return _deep_py(n, nb, k, oc, uc, anyU)

def ZhatS(G, depth=1, oddcycle=False, uniquecover=False, anyU=False, backend="auto"):
    """Schur forcing number of the given depth (depth=1 is the paper's Zhat_S; depth=0 is Zhat).
    oddcycle / uniquecover switch on the extra cover rules.  M(G) <= value.
    backend: 'auto' (compiled hyb.c when found and n >= 7), 'c', or 'python'."""
    n, nb = _adj(G)
    return _sum_components(_deep_conn, n, nb, depth, oddcycle, uniquecover, anyU, backend)

