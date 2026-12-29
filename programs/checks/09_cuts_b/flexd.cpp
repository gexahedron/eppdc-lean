// Flexibility server.  Reads queries, one per line:   MODE n e1 e2 ...   with e = "ab", digits, a<b.
// Vertices 0..n-1 in natural order.  MODE:
//   F  ordinary order: starts v^-, v^+                       (systems of the paper)
//   N  as F, only systems whose arm at 0^+ is nontrivial      (fully linked single unit)
//   S  vertex 0 has two POSITIVE starts, both with nontrivial arms (strong double system)
// Answer: 1 flexible, 0 not flexible (exhaustive), -1 undecided (n = 7, node budget), one per line.
// A perfect matching of the 2n ports is closed by a system iff the union with the terminal matching is one
// cycle.  Randomised search with restarts first; if some matching stays unanswered, exhaustive enumeration.
#include <cstdio>
#include <cstring>
#include <vector>
#include <set>
#include <string>
#include <sstream>
#include <iostream>
#include <random>
#include <algorithm>
using namespace std; typedef unsigned long long u64;
struct Arm{u64 em;int term;};
static mt19937 rng(12345);
struct Chk{ int n,m,sg[16],org[16]; int adj[8][8]; vector<Arm> arms[16]; int cnt[32],tc[8],tf[8]{},mate[16]; int lo[32],hi[32];
  vector<vector<signed char>> un; long long budget; bool stop; set<vector<signed char>> seen; int order[16];
  char mode;
  void gen(int s,int v,int vis,u64 em){ if(!((mode=='N'&&s==1&&em==0)||(mode=='S'&&s<2&&em==0))) arms[s].push_back({em,v});
    for(int w=0;w<n;w++) if(adj[v][w]>=0&&!(vis>>w&1)){ if(sg[s]>0?w<=org[s]:w>=org[s]) continue; gen(s,w,vis|1<<w,em|1ULL<<adj[v][w]);} }
  void found(){ vector<signed char> A(mate,mate+2*n); if(!seen.insert(A).second) return;
    size_t k=0; for(size_t i=0;i<un.size();i++){ auto&M=un[i]; int p=0,c=0; do{ p=M[(int)A[p]]; c++; }while(p); if(c!=n){ if(k!=i) un[k]=un[i]; k++; } }
    un.resize(k); if(!k) stop=true; }
  void dfs(int i){ if(stop) return; if(budget--<=0){return;} if(i==2*n){ for(int e=0;e<m;e++) if(cnt[e]!=2) return; found(); return; }
    int s=order[i];
    for(const Arm&a:arms[s]){ if(tc[a.term]==2) continue; bool ok=true; for(int e=0;e<m;e++) if((a.em>>e&1)&&cnt[e]==2){ok=false;break;} if(!ok) continue;
      for(int e=0;e<m;e++) if(a.em>>e&1) cnt[e]++;
      int t=a.term,old=tf[t]; tc[t]++; if(tc[t]==1) tf[t]=s; else {mate[s]=tf[t];mate[tf[t]]=s;}
      bool feas=true; for(int e=0;e<m&&feas;e++) if(cnt[e]<2){int av=0,need=2-cnt[e]; for(int j=i+1;j<2*n&&av<need;j++){int q=order[j]; if(sg[q]>0?org[q]<=lo[e]:org[q]>=hi[e]) av++;} if(av<need) feas=false;}
      if(feas) dfs(i+1);
      tc[t]--; tf[t]=old; for(int e=0;e<m;e++) if(a.em>>e&1) cnt[e]--; if(stop||budget<=0) return; } }
  static void allM(vector<int>&p,vector<signed char>&M,vector<vector<signed char>>&out){ if(p.empty()){out.push_back(M);return;} int a=p[0]; for(size_t k=1;k<p.size();k++){int b=p[k]; vector<int> q; for(size_t j=1;j<p.size();j++) if(j!=k) q.push_back(p[j]); M[a]=b;M[b]=a; allM(q,M,out);} }
  int run(){ for(int s=0;s<2*n;s++){org[s]=s/2; sg[s]=(s&1)?1:-1;} if(mode=='S') sg[0]=1; for(int s=0;s<2*n;s++){arms[s].clear(); gen(s,org[s],1<<org[s],0);} seen.clear(); un.clear(); vector<int>p; for(int i=0;i<2*n;i++)p.push_back(i); vector<signed char>M(2*n); allM(p,M,un); stop=false;
    for(int r=0;r<4000&&!stop;r++){ memset(cnt,0,sizeof cnt);memset(tc,0,sizeof tc); for(int s=0;s<2*n;s++){order[s]=s; shuffle(arms[s].begin(),arms[s].end(),rng);} if(r%2) shuffle(order,order+2*n,rng); budget=3000; dfs(0);} 
    if(stop) return 1; memset(cnt,0,sizeof cnt);memset(tc,0,sizeof tc); for(int s=0;s<2*n;s++)order[s]=s; budget=(n<=6?4000000000000LL:3000000000LL); dfs(0); if(stop) return 1; return budget>0?0:-1; }
};
int main(){ string line; while(getline(cin,line)){ stringstream ss(line); Chk c; string mo; ss>>mo>>c.n; c.mode=mo[0]; memset(c.adj,-1,sizeof c.adj); c.m=0; string e; while(ss>>e){int a=e[0]-'0',b=e[1]-'0'; if(a>b)swap(a,b); c.lo[c.m]=a;c.hi[c.m]=b;c.adj[a][b]=c.adj[b][a]=c.m++;} printf("%d\n",c.run()); fflush(stdout);} }
