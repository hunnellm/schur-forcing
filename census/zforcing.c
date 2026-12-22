/* reads "graph6 Z Zh ..." lines, recomputes Z and Zh by brute force from the definitions, prints the lines that disagree and a count */
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
static int n, N[12], set[1024], start[12];
static int col(int B,int L,int std){ int full=(1<<n)-1, old; do{ old=B; for(int z=0;z<n;z++){ if(std && !(B>>z&1)) continue; int w=(N[z]|((L>>z&1)<<z))&~B; if(w && !(w&(w-1))) B|=w; } }while(B!=old); return B==full; }
int main(){ char s[400]; long c=0,bad=0; while(fgets(s,400,stdin)){ char g[40]; int z,zh; if(sscanf(s,"%39s %d %d",g,&z,&zh)!=3) continue; n=g[0]-63; memset(N,0,sizeof N); int b=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++,b++) if((g[1+b/6]-63)>>(5-b%6)&1){N[i]|=1<<j;N[j]|=1<<i;}
  int k=0; for(int m=0;m<=n;m++){start[m]=k; for(int B=0;B<1<<n;B++) if(__builtin_popcount(B)==m) set[k++]=B;} start[n+1]=k;
  int Z=0; for(int i=0;i<k;i++) if(col(set[i],0,1)){Z=__builtin_popcount(set[i]);break;}
  /* Zh: start from m = 0 and raise m while some loop set has no forcing set of size m */
  int m=0; for(int L=0;L<1<<n;L++) for(;;){ int ok=0; for(int i=start[m];i<start[m+1];i++) if(col(set[i],L,0)){ok=1; int t=set[start[m]]; (void)t; break;} if(ok) break; m++; }
  c++; if(Z!=z||m!=zh){bad++; printf("%s Z=%d Zh=%d file %d %d\n",g,Z,m,z,zh);} }
  printf("checked %ld, disagreements %ld\n",c,bad); }
