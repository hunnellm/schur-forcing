# admissible depth-k configuration of H_9 with no forcing set of size 4 (k = 8 covers every depth)
import sys, json, itertools, time, networkx as nx
from pysat.solvers import Cadical153
G=nx.from_graph6_bytes(b'HEhbtjk'); n=9; N=[set(G[v]) for v in range(n)]
def minor(R,C,L):
    "det A[R,C] as {monomial: coefficient}; a monomial is a sorted tuple of variables"
    polys={0:{():1}}
    for i in R:
        new={}
        for mask,P in polys.items():
            for c,j in enumerate(C):
                if mask>>c&1 or not (j in N[i] or (i==j and i in L)): continue
                sg=-1 if bin(mask>>(c+1)).count('1')&1 else 1
                D=new.setdefault(mask|1<<c,{}); v=(min(i,j),max(i,j))
                for m,k in P.items():
                    mm=tuple(sorted(m+(v,))); D[mm]=D.get(mm,0)+sg*k
        polys=new
    return {m:k for m,k in polys.get((1<<len(C))-1,{}).items() if k}
def conn(U):
    U=set(U); S={min(U)}; st=list(S)
    while st:
        for y in N[st.pop()]&U-S: S.add(y); st.append(y)
    return S==U
def solve(L,k,verbose=True):
    L=set(L); lit={}; cnt=[0]; cl=[]; info={}
    def status(R,C):
        key=tuple(sorted((tuple(sorted(R)),tuple(sorted(C)))))
        if key not in lit:
            t=len(minor(key[0],key[1],L)); cnt[0]+=1; lit[key]=cnt[0]; info[key]=t
            if t==0: cl.append([-cnt[0]])
            if t==1: cl.append([cnt[0]])
        return lit[key]
    rows=[]
    for s in range(1,k+1):
        for U in itertools.combinations(range(n),s):
            if not conn(U): continue
            U=set(U); dU=set().union(*(N[u] for u in U))-U
            if not dU: continue
            nu=status(U,U)
            for z in dU:
                sup={z:status(U|{z},U|{z})}
                for t in range(n):
                    if t in U or t==z: continue
                    if t in dU: sup[t]=status(U|{z},U|{t})
                    elif t in N[z]: sup[t]=True
                rows.append((nu,sup))
    loop=[N[v]|({v} if v in L else set()) for v in range(n)]
    q={}
    for s in range(1,6):
        for F in itertools.combinations(range(n),s):
            if any(len(r&set(F))==1 for r in loop): continue
            cnt[0]+=1; q[F]=cnt[0]
    for F,f in q.items():
        for nu,sup in rows:
            inF=[(v,sup[v]) for v in F if v in sup]
            for v,x in inF:
                o=[y for w,y in inF if w!=v]
                if True in o: continue
                cl.append([-f,-nu]+([] if x is True else [-x])+o)
    for B in itertools.combinations(range(n),4):
        cl.append([f for F,f in q.items() if not set(F)&set(B)])
    S=Cadical153(bootstrap_with=cl); t0=time.time(); ok=S.solve()
    if verbose: print(sorted(L),'depth',k,'minors',len(lit),'free',sum(v>1 for v in info.values()),'rows',len(rows),'clauses',len(cl),'SAT' if ok else 'UNSAT',round(time.time()-t0,1),'s',flush=True)
    if not ok: return None
    M=set(x for x in S.get_model() if x>0)
    return {str(k):int(v in M) for k,v in lit.items()},info,rows,loop,M
if __name__=='__main__':
    for L in [(),(0,2,6,8),(0,1,2,6,7,8),tuple(range(9))]:
        t=time.time(); r=solve(L,int(sys.argv[1])); print('  total',round(time.time()-t,1),flush=True)
        if r: json.dump({'L':list(L),'k':int(sys.argv[1]),'status':r[0]},open('h9cfg_%s_%s.json'%(sys.argv[1],''.join(map(str,L)) or 'none'),'w'))
