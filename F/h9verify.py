# independent check: rebuild rows from saved statuses, brute force all 4-sets; admissibility via sympy determinants
import ast, json, glob, itertools, networkx as nx, sympy as sp, random
from h9sat import minor, conn, N, n, G
def rows_from(L,k,st):
    L=set(L); rows={frozenset(N[v]|({v} if v in L else set())) for v in range(n)}; key=lambda R,C:tuple(sorted((tuple(sorted(R)),tuple(sorted(C)))))
    for s in range(1,k+1):
        for U in itertools.combinations(range(n),s):
            if not conn(U): continue
            U=set(U); dU=set().union(*(N[u] for u in U))-U
            if not dU or not st(key(U,U)): continue
            for z in dU:
                S={t for t in N[z] if t not in U and t not in dU}
                if st(key(U|{z},U|{z})): S.add(z)
                S|={t for t in dU-{z} if st(key(U|{z},U|{t}))}
                rows.add(frozenset(S))
    return rows
def forces(B,rows):
    b=set(B); ch=True
    while ch:
        ch=False
        for r in rows:
            d=r-b
            if len(d)==1: b|=d; ch=True
    return len(b)==n
def value(rows): return next(m for m in range(n+1) if any(forces(B,rows) for B in itertools.combinations(range(n),m)))
if __name__=='__main__':
    for f in sorted(glob.glob('h9cfg_8_*.json')):
        d=json.load(open(f)); st={ast.literal_eval(k):v for k,v in d['status'].items()}; L=set(d['L'])
        rows=rows_from(L,8,lambda k:st[k]); a={}
        def e(i,j): return sp.Symbol('a%d%d'%(min(i,j),max(i,j))) if (j in N[i] or (i==j and i in L)) else 0
        random.seed(1); bad=0
        for (R,C),v in random.sample(sorted(st.items()),250):
            P=sp.expand(sp.Matrix(len(R),len(C),lambda i,j:e(R[i],C[j])).det(method='berkowitz')); t=0 if P==0 else len(sp.Add.make_args(P))
            if t!=len(minor(R,C,L)) or (t==0 and v) or (t==1 and not v): bad+=1
        print(f,'value',value(rows),'inadmissible statuses in a sample of 250:',bad,'all statuses admissible:',all(not((len(minor(R,C,L))==0 and v) or (len(minor(R,C,L))==1 and not v)) for (R,C),v in st.items()),flush=True)
    # the simplest configuration: status 1 only for monomials
    from h9sat import solve
    res=[]
    for m in range(512):
        L={v for v in range(n) if m>>v&1}
        memo={}
        def st(k):
            if k not in memo: memo[k]=int(len(minor(k[0],k[1],L))==1)
            return memo[k]
        loop=rows_from(L,0,st)
        if any(forces(B,loop) for B in itertools.combinations(range(n),4)): continue
        res.append((value(rows_from(L,8,st)),tuple(sorted(L))))
    from collections import Counter
    print('monomial-only configuration, hard loop sets:',Counter(v for v,_ in res)); print([L for v,L in res if v==5][:20])
