// Does a given family of perfect matchings close every exterior matching?
// stdin: p F, then F lines of p mates.  argv[1] = "all" or a number of random exterior matchings.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <random>
using namespace std;
int p,F; vector<vector<int>> A; long long tested=0,bad=0,tries=0; int M[32]; int last=0;
bool closes(const int*a){int q=0,c=0;do{q=M[a[q]];c+=2;}while(q);return c==p;}
void test(){tested++; for(int k=0;k<F;k++){int i=(last+k)%F;tries++; if(closes(A[i].data())){last=i;return;}} bad++;}
void rec(int used){int u=0;while(u<p&&(used>>u&1))u++; if(u==p){test();return;}
 for(int v=u+1;v<p;v++) if(!(used>>v&1)){M[u]=v;M[v]=u;rec(used|1<<u|1<<v);}}
int main(int c,char**v){ if(scanf("%d %d",&p,&F)!=2) return 1; A.assign(F,vector<int>(p)); for(auto&a:A)for(int&x:a) if(scanf("%d",&x)!=1) return 1;
 if(!strcmp(v[1],"all")) rec(0); else {long long n=atoll(v[1]); mt19937_64 g(20261229); vector<int> o(p); for(int i=0;i<p;i++)o[i]=i;
  for(long long t=0;t<n;t++){for(int i=p-1;i>0;i--)swap(o[i],o[g()%(i+1)]); for(int i=0;i<p;i+=2){M[o[i]]=o[i+1];M[o[i+1]]=o[i];} test();}}
 printf("%lld %lld\n",tested,bad);}
