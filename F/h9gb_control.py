# rank <= 4 over C for H_9 with a fixed loop set: Groebner basis over Q of the bordered 5x5 minors, all variables inverted
import sys, subprocess, itertools, networkx as nx, time
SING=sys.argv[1]; n=9
if sys.argv[3]=='R':
    G=nx.Graph(); G.add_edges_from((3*i+a,3*i+b) for i in range(3) for a in range(3) for b in range(a)); G.add_edges_from((3*a+i,3*b+i) for i in range(3) for a in range(3) for b in range(a))
else:
    G=nx.circulant_graph(9,[1,3])
orb=[(),tuple(range(9))]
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
    if '-v' in sys.argv: print(s[:1500]); print(o)
    return R,C,o,round(time.time()-t,1)
from concurrent.futures import ThreadPoolExecutor
with ThreadPoolExecutor(2) as ex:
    for L,res in zip(orb,ex.map(job,orb)): print(L,res,flush=True)
