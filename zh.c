/* print Zhat_S of each graph6 line; with an argument v also W and P at v */
#include "sf.h"
int main(int argc,char**argv){
  char line[256];
  while(fgets(line,sizeof line,stdin)){
    line[strcspn(line,"\r\n")]=0; if(!line[0]) continue;
    char*sp=strchr(line,' '); int v=-1; if(sp){*sp=0; v=atoi(sp+1);}
    Graph g; parse_g6(line,&g); build_keys(&g); int n=g.n; M full=(1u<<n)-1;
    int F=zhat(&g,full,0);
    if(v<0) printf("%s %d\n",line,F);
    else printf("%s v=%d F=%d W=%d P=%d\n",line,v,F,zhat(&g,full&~(1u<<v),0),zhat(&g,full,1u<<v));
    fflush(stdout);
  }
}
