/* Schur forcing core: configurations, rows, closure, Z_S, Zhat_S with branch and bound.
   Written from Def. "Schur configurations and Schur forcing" of zhat-schur-paper.tex. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint32_t M;
#define MAXN 20
#define MAXR 400
#define MAXK 1200
static inline int pc(M x){return __builtin_popcount(x);}
static inline int lsb(M x){return __builtin_ctz(x);}

typedef struct { int n; M adj[MAXN]; } Graph;

/* key indexing */
static int sidx[MAXN][MAXN];
static int tidx[MAXN][MAXN][MAXN];
typedef struct { char kind; int y,z,t; } Key;   /* kind 's': y<z ; 't': y apex, z<t */
static Key keys[MAXK]; static int nkeys;

static void build_keys(const Graph*g){
  nkeys=0; int n=g->n;
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++) if(g->adj[a]>>b&1){ sidx[a][b]=sidx[b][a]=nkeys; keys[nkeys++] =(Key){'s',a,b,-1}; }
  for(int y=0;y<n;y++){ M Ny=g->adj[y];
    for(int z=0;z<n;z++) if(Ny>>z&1) for(int t=z+1;t<n;t++) if((Ny>>t&1)&&(g->adj[z]>>t&1)){
      tidx[y][z][t]=tidx[y][t][z]=nkeys; keys[nkeys++]=(Key){'t',y,z,t}; } }
}

typedef struct { M base; int nd; int dv[MAXN]; int dk[MAXN]; } Row;
typedef struct { int nr; Row r[MAXR]; } Rows;

/* rows of G[verts] with loop set L; tag[i] records origin (for analysis): -1 plain row of u, else y*MAXN+z */
static int rowtag_u[MAXR], rowtag_y[MAXR];
static void build_rows(const Graph*g, M verts, M L, Rows*R){
  R->nr=0;
  for(M s=verts;s;s&=s-1){int u=lsb(s); Row*r=&R->r[R->nr]; r->base=(g->adj[u]&verts)|((L>>u&1)?(1u<<u):0); r->nd=0; rowtag_u[R->nr]=u; rowtag_y[R->nr]=-1; R->nr++;}
  for(M s=verts&L;s;s&=s-1){int y=lsb(s); M Ny=g->adj[y]&verts;
    for(M s2=Ny;s2;s2&=s2-1){int z=lsb(s2); M Nz=g->adj[z]&verts; Row*r=&R->r[R->nr]; r->nd=0;
      M d=(Nz^Ny)&~(1u<<y)&~(1u<<z);
      if(!(L>>z&1)) d|=1u<<z; else {r->dv[r->nd]=z; r->dk[r->nd]=sidx[y][z]; r->nd++;}
      for(M s3=Nz&Ny;s3;s3&=s3-1){int t=lsb(s3); r->dv[r->nd]=t; r->dk[r->nd]=tidx[y][z][t]; r->nd++;}
      r->base=d; rowtag_u[R->nr]=z; rowtag_y[R->nr]=y; R->nr++; } }
}
/* concrete rows under assignment a[k] in {0,1,-1} */
typedef struct { int nr; M m[MAXR]; M und[MAXR]; } CRows;
static void concretize(const Rows*R, const signed char*a, CRows*C){
  C->nr=R->nr;
  for(int i=0;i<R->nr;i++){ M m=R->r[i].base, u=0; for(int j=0;j<R->r[i].nd;j++){int k=R->r[i].dk[j]; if(a[k]<0) u|=1u<<R->r[i].dv[j]; else if(a[k]) m|=1u<<R->r[i].dv[j];} C->m[i]=m; C->und[i]=u; }
}
static M closure(const CRows*C, M S){
  int ch=1; while(ch){ ch=0; for(int i=0;i<C->nr;i++){ if(C->und[i]&~S) continue; M w=C->m[i]&~S; if(w && !(w&(w-1))){ S|=w; ch=1; } } }
  return S;
}
/* does some B subset of pool with |B|=k have closure(B|fixed) superset verts ? */
static int exists_k(const CRows*C, M verts, M pool, M fixed, int k){
  int idx[MAXN], np=0; for(M s=pool;s;s&=s-1) idx[np++]=lsb(s);
  if(k>np) return 0;
  if(k==0) return (closure(C,fixed)&verts)==verts;
  int c[MAXN]; for(int i=0;i<k;i++) c[i]=i;
  while(1){ M B=fixed; for(int i=0;i<k;i++) B|=1u<<idx[c[i]];
    if((closure(C,B)&verts)==verts) return 1;
    int i=k-1; while(i>=0 && c[i]==np-k+i) i--; if(i<0) break; c[i]++; for(int j=i+1;j<k;j++) c[j]=c[j-1]+1; }
  return 0;
}
static int zmin_from(const CRows*C, M verts, M fixed, int start){
  M pool=verts&~fixed; for(int k=start;k<=pc(pool);k++) if(exists_k(C,verts,pool,fixed,k)) return k; return 999;
}
static int zmin(const CRows*C, M verts, M fixed){ return zmin_from(C,verts,fixed,0); }

/* keys used by rows R */
static int used_keys(const Rows*R, int*ks){
  static char seen[MAXK]; memset(seen,0,nkeys); int nk=0;
  for(int i=0;i<R->nr;i++) for(int j=0;j<R->r[i].nd;j++){int k=R->r[i].dk[j]; if(!seen[k]){seen[k]=1; ks[nk++]=k;}}
  return nk;
}

/* ---------- Zhat with branch and bound ---------- */
typedef void (*cfg_cb)(M L, const signed char*a, int val, void*ctx);
static int bb_best; static Rows bb_R; static int bb_ks[MAXK], bb_nk; static signed char bb_a[MAXK];
static M bb_verts, bb_fixed; static int bb_all; static cfg_cb bb_cb; static void*bb_ctx; static M bb_L;
static void bb_rec(int i){
  CRows C; concretize(&bb_R,bb_a,&C);
  int ub;
  if(i<bb_nk){
    /* prune if a forcing set of size <= best exists (strict prune when bb_all: need < best) */
    int target = bb_all? bb_best-1 : bb_best;
    if(target>=0 && target<=pc(bb_verts&~bb_fixed) && exists_k(&C,bb_verts,bb_verts&~bb_fixed,bb_fixed,target)) return;
    for(int v=1;v>=0;v--){ bb_a[bb_ks[i]]=v; bb_rec(i+1); } bb_a[bb_ks[i]]=-1; return;
  }
  ub=zmin_from(&C,bb_verts,bb_fixed, bb_best>0? (bb_all? bb_best-1: bb_best) :0);
  /* zmin_from with start s returns >= s; if real min < s, exists_k at s is true anyway (monotone), so value s means <= s */
  if(ub>bb_best){ bb_best=ub; if(bb_cb) bb_cb(bb_L,bb_a,-1,bb_ctx); /* signal reset */ }
  if(ub==bb_best && bb_cb) bb_cb(bb_L,bb_a,ub,bb_ctx);
}
/* Lfilter: mask of loops allowed to vary... we pass explicit list of loop sets via callback-free loop */
static int zhat_gen(const Graph*g, M verts, M fixed, int all, cfg_cb cb, void*ctx, M Lmask_force_on, M Lmask_force_off){
  bb_best=-1; bb_verts=verts; bb_fixed=fixed; bb_all=all; bb_cb=cb; bb_ctx=ctx;
  M free=verts&~Lmask_force_on&~Lmask_force_off;
  int fidx[MAXN], nf=0; for(M s=free;s;s&=s-1) fidx[nf++]=lsb(s);
  for(long sub=0; sub<(1L<<nf); sub++){
    M L=Lmask_force_on&verts; for(int i=0;i<nf;i++) if(sub>>i&1) L|=1u<<fidx[i];
    bb_L=L; build_rows(g,verts,L,&bb_R); bb_nk=used_keys(&bb_R,bb_ks);
    memset(bb_a,-1,nkeys); bb_rec(0);
  }
  return bb_best;
}
static int zhat(const Graph*g, M verts, M fixed){ return zhat_gen(g,verts,fixed,0,NULL,NULL,0,0); }

/* Z_S of a fully specified configuration */
static int zconf(const Graph*g, M verts, M L, const signed char*a, M fixed){
  Rows R; build_rows(g,verts,L,&R); CRows C; concretize(&R,a,&C); return zmin(&C,verts,fixed);
}

/* graph6 */
static int parse_g6(const char*s, Graph*g){
  int n=s[0]-63; g->n=n; memset(g->adj,0,sizeof g->adj); int k=0; const char*p=s+1; int bitpos=5, val=*p-63;
  for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int b=(val>>bitpos)&1; if(b){g->adj[i]|=1u<<j; g->adj[j]|=1u<<i;} bitpos--; if(bitpos<0){p++; val=*p-63; bitpos=5;} k++; }
  return n;
}

/* maximize zmin over completions of partial assignment a (keys with a[k]<0 that are used by rows are free) for fixed L */
static int bb2_best; static Rows bb2_R; static int bb2_ks[MAXK], bb2_nk; static signed char bb2_a[MAXK]; static M bb2_verts,bb2_fixed;
static void bb2_rec(int i){
  CRows C; concretize(&bb2_R,bb2_a,&C);
  if(i<bb2_nk){
    int target=bb2_best;
    if(target>=0 && target<=pc(bb2_verts&~bb2_fixed) && exists_k(&C,bb2_verts,bb2_verts&~bb2_fixed,bb2_fixed,target)) return;
    for(int v=1;v>=0;v--){ bb2_a[bb2_ks[i]]=v; bb2_rec(i+1);} bb2_a[bb2_ks[i]]=-1; return; }
  int ub=zmin_from(&C,bb2_verts,bb2_fixed,bb2_best>0?bb2_best:0); if(ub>bb2_best) bb2_best=ub;
}
static int maxcompl(const Graph*g, M verts, M L, const signed char*a, M fixed){
  build_rows(g,verts,L,&bb2_R); int ks[MAXK]; int nk=used_keys(&bb2_R,ks);
  memcpy(bb2_a,a,nkeys); bb2_nk=0; for(int i=0;i<nk;i++) if(bb2_a[ks[i]]<0) bb2_ks[bb2_nk++]=ks[i];
  bb2_verts=verts; bb2_fixed=fixed; bb2_best=-1; bb2_rec(0); return bb2_best;
}
/* is key k "at v": sigma(y,v), tau_v(.,.) [faithful], tau_y(v,t) [nonfaithful] */
static int key_sv(int k,int v){ return keys[k].kind=='s' && (keys[k].y==v||keys[k].z==v); }
static int key_tv(int k,int v){ return keys[k].kind=='t' && keys[k].y==v; }
static int key_tyv(int k,int v){ return keys[k].kind=='t' && keys[k].y!=v && (keys[k].z==v||keys[k].t==v); }

/* collect all optimal configurations */
typedef struct { M L; signed char a[MAXK]; } Cfg;
static Cfg*cfgs; static int ncfg, capcfg;
static void collect_cb(M L,const signed char*a,int val,void*ctx){
  if(val<0){ ncfg=0; return; }
  if(ncfg==capcfg){ capcfg=capcfg?2*capcfg:64; cfgs=realloc(cfgs,capcfg*sizeof(Cfg)); }
  cfgs[ncfg].L=L; memcpy(cfgs[ncfg].a,a,nkeys); ncfg++;
}
