# rank <= 4 over C for H_9 with a fixed loop set: Groebner basis over Q of the bordered 5x5 minors, all variables inverted
import sys, subprocess, itertools, networkx as nx, time
SING=sys.argv[1]; G=nx.from_graph6_bytes(b'HEhbtjk'); n=9
N=[set(G[v]) for v in range(n)]
def forced(b,L):
    b=set(b)
    while True:
        new=set()
        for v in range(n):
            d=(N[v]|({v} if v in L else set()))-b
            if len(d)==1: new|=d
        if not new: return len(b)==n
        b|=new
orb=[L for s in range(n+1) for L in itertools.combinations(range(n),s) if not any(forced(c,set(L)) for c in itertools.combinations(range(n),4))]
def job(L):
    tree=set(map(frozenset,nx.bfs_tree(G,2).to_undirected().edges))
    name={}
    for u,v in G.edges: name[u,v]=name[v,u]='1' if frozenset((u,v)) in tree else 'e%d%d'%(min(u,v),max(u,v))
    for u in L: name[u,u]='d%d'%u
    nz=lambda i,j:(i,j) in name
    def pms(R,C):
        if not R: return 1
        return sum(pms(R[1:],[c for c in C if c!=j]) for j in C if nz(R[0],j))
    best=None
    for R in itertools.combinations(range(n),4):
        for C in itertools.combinations(range(n),4):
            if pms(list(R),list(C))==1:
                cost=sum(nz(i,j) for i in range(n) for j in C)+sum(nz(i,j) for i in R for j in range(n))
                if best is None or cost<best[0]: best=(cost,R,C)
    _,R,C=best
    var=sorted({v for v in name.values() if v!='1'}); inv=['i'+v for v in var]
    s='LIB "general.lib"; ring r=0,(%s),dp; option(redSB);\n'%','.join(inv+var)
    s+='matrix A[9][9]; '+''.join('A[%d,%d]=%s; '%(i+1,j+1,v) for (i,j),v in name.items())+'\nideal I;\n'
    for i in range(n):
        if i in R: continue
        for j in range(n):
            if j in C: continue
            r=','.join(str(x+1) for x in R+(i,)); c=','.join(str(x+1) for x in C+(j,))
            s+='I=I,det(submat(A,intvec(%s),intvec(%s)));\n'%(r,c)
    s+=''.join('I=I,%s*%s-1;\n'%(a,b) for a,b in zip(inv,var))
    s+='ideal J=slimgb(I); print(reduce(1,J)==0); print(size(J));\n'
    t=time.time()
    try: o=subprocess.run([SING,'-q'],input=s,capture_output=True,text=True,timeout=float(sys.argv[2])).stdout.split()
    except subprocess.TimeoutExpired: o=['timeout']
    return R,C,o,round(time.time()-t,1)
from concurrent.futures import ThreadPoolExecutor
with ThreadPoolExecutor(2) as ex: res=list(ex.map(job,orb))
print('loop sets with Z = 5:',len(orb)); print('rank <= 4 impossible over C (Groebner basis is 1):',sum(r[2]==['1','1'] for r in res)); print('slowest:',max(r[3] for r in res),'s')
