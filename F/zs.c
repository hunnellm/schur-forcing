// Zhat_S by branch and bound: is there a Schur configuration that no set of size b forces? (written from def:schur)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n,N[16],L; static int ns,sa[400],sb[400],sy[400]; static signed char st[400]; // sy=-1: sigma(sa,sb); else tau_sy(sa,sb)
static int sid[16][16],tid[16][16][16]; static int R[300][3]; static int seeds[9000],nseed; static long nodes;
static int build(){int m=0;for(int u=0;u<n;u++){R[m][0]=N[u]|((L>>u&1)<<u);R[m][1]=0;R[m++][2]=-1;}
 for(int y=0;y<n;y++)if(L>>y&1)for(int z=0;z<n;z++)if(N[y]>>z&1){int d=(N[z]^N[y])&~(1<<y)&~(1<<z),q=0;
  for(int t=0;t<n;t++)if((N[z]&N[y])>>t&1){int s=st[tid[y][z][t]];if(s==1)d|=1<<t;else if(s<0)q|=1<<t;}
  if(!(L>>z&1))d|=1<<z;else{int s=st[sid[y][z]];if(s==1)d|=1<<z;else if(s<0)q|=1<<z;}
  R[m][0]=d;R[m][1]=q;R[m++][2]=y*16+z;}return m;}
static int close_(int m,int B){int ch=1;while(ch){ch=0;for(int i=0;i<m;i++){int w=R[i][0]&~B;if(w&&!(w&(w-1))&&!(R[i][1]&~B)){B|=w;ch=1;}}}return B;}
static int rec(){nodes++;int m=build(),F=(1<<n)-1,best=-1,bc=0;for(int i=0;i<nseed;i++){int C=close_(m,seeds[i]);if(C==F){int t=seeds[i];memmove(seeds+1,seeds,i*sizeof(int));seeds[0]=t;return 0;}int c=__builtin_popcount(C);if(c>bc){bc=c;best=C;}}
 // branch on an undecided status in a row that is close to forcing for the best stuck set
 int v=-1,bs=99;for(int i=0;i<m;i++){int q=R[i][1]&~best;if(!q)continue;int k=__builtin_popcount((R[i][0]|R[i][1])&~best);if(k<bs){bs=k;int t=__builtin_ctz(q),y=R[i][2]/16,z=R[i][2]%16;v=t==z?sid[y][z]:tid[y][z][t];}}
 if(v<0){for(int i=0;i<ns;i++)if(st[i]<0){v=-2;}if(v==-2){/* undecided entries never matter for best; decide any */for(int i=0;i<ns;i++)if(st[i]<0){v=i;break;}}else return 1;}
 for(int s=0;s<2;s++){st[v]=s;if(rec())return 1;}st[v]=-1;return 0;}
static int zl(int b){int F=(1<<n)-1;for(int i=0;i<nseed;i++){int B=seeds[i],ch=1;while(ch){ch=0;for(int u=0;u<n;u++){int w=(N[u]|((L>>u&1)<<u))&~B;if(w&&!(w&(w-1))){B|=w;ch=1;}}}if(B==F)return 1;}return 0;}
int main(int c,char**v){int b=atoi(v[1]);n=atoi(v[2]);for(int i=3;i+1<c;i+=2){int a=atoi(v[i]),e=atoi(v[i+1]);N[a]|=1<<e;N[e]|=1<<a;}
 for(int B=0;B<1<<n;B++)if(__builtin_popcount(B)==b)seeds[nseed++]=B;int hard=0,win=0;
 for(L=0;L<1<<n;L++){if(zl(b))continue;hard++;ns=0;for(int y=0;y<n;y++)if(L>>y&1)for(int z=0;z<n;z++)if(N[y]>>z&1){if((L>>z&1)&&y<z){sid[y][z]=sid[z][y]=ns;st[ns++]=-1;}
   for(int t=z+1;t<n;t++)if((N[y]>>t&1)&&(N[z]>>t&1)){tid[y][z][t]=tid[y][t][z]=ns;st[ns++]=-1;}}
  if(rec()){win++;}}
 printf("b=%d: loop sets that need more than b: %d, of these with a Schur configuration that needs more than b: %d (nodes %ld)\n",b,hard,win,nodes);}
