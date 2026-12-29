// Copy of ../flex.cpp with the extra mode "fam": stdin holds  P K  and K matchings (P mates each); prints whether
// every perfect matching of the P ports is closed by one of them.
// Independent brute-force checker for "flexible orders" (my own reading of the definitions).
// Vertices 0..n-1 in the given order. Starts: 2*i = i^-, 2*i+1 = i^+.
// Arm at i^+: simple path from i, all later vertices > i; at i^-: all later vertices < i.
// System: one arm per start, every edge used exactly twice, every vertex is the last vertex of exactly two arms.
// A = perfect matching of starts with a common last vertex. Flexible: for every perfect matching M of the
// 2n starts some system has A ∪ M a single cycle (a common pair is a 2-cycle).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <set>
#include <string>
#include <algorithm>
#include <numeric>
using namespace std;
typedef unsigned long long u64;
struct Arm { u64 emask; int term; };
struct Checker {
  int n; vector<vector<int>> adj; int eid[8][8]; int m;
  vector<vector<Arm>> arms; // per start
  set<vector<int>> As;      // matchings: mate[start]
  void genArms(int i, int sign, int v, int vis, u64 em, vector<Arm>& out){
    out.push_back({em, v});
    for(int w=0;w<n;w++) if(adj[v][w] && !(vis>>w&1)){
      if(sign>0 && w<=i) continue; if(sign<0 && w>=i) continue;
      genArms(i,sign,w,vis|1<<w,em|(1ULL<<eid[v][w]),out);
    }
  }
  int cnt[32]; int tcount[8]; int tfirst[8]{}; vector<int> mate;
  long long nsys=0;
  void dfs(int s){
    if(s==2*n){ for(int e=0;e<m;e++) if(cnt[e]!=2) return; nsys++; As.insert(mate); return; }
    // pruning: an edge {a,b} a<b can only be used by starts i^+ with i<=a ... keep simple
    for(const Arm& a: arms[s]){
      if(tcount[a.term]==2) continue;
      bool ok=true; u64 em=a.emask; while(em){int e=__builtin_ctzll(em); em&=em-1; if(cnt[e]==2){ok=false;break;}}
      if(!ok) continue;
      em=a.emask; while(em){int e=__builtin_ctzll(em); em&=em-1; cnt[e]++;}
      int t=a.term; tcount[t]++; int old=tfirst[t];
      if(tcount[t]==1) tfirst[t]=s; else { mate[s]=tfirst[t]; mate[tfirst[t]]=s; }
      // feasibility: edges whose later users are exhausted
      bool feas=true;
      // edge (a<b) can be used by start i^+ only if i<=a, by i^- only if i>=b. starts processed in index order
      // remaining starts are > s. start index 2i (i^-), 2i+1 (i^+).
      for(int e=0;e<m && feas;e++) if(cnt[e]<2){ int need=2-cnt[e]; int avail=0;
        int ea=elo[e], eb=ehi[e];
        for(int s2=s+1;s2<2*n && avail<need;s2++){ int i=s2/2; if(s2&1){ if(i<=ea) avail++; } else { if(i>=eb) avail++; } }
        if(avail<need) feas=false; }
      if(feas) dfs(s+1);
      if(tcount[t]==2){ mate[tfirst[t]]=-1; mate[s]=-1; } else tfirst[t]=old;
      tcount[t]--; em=a.emask; while(em){int e=__builtin_ctzll(em); em&=em-1; cnt[e]--;}
    }
  }
  vector<int> elo, ehi;
  void build(int n_, const vector<pair<int,int>>& edges){
    n=n_; adj.assign(n, vector<int>(n,0)); m=0; elo.clear(); ehi.clear(); memset(eid,-1,sizeof eid);
    for(auto&e:edges){ int a=min(e.first,e.second), b=max(e.first,e.second); adj[a][b]=adj[b][a]=1; eid[a][b]=eid[b][a]=m++; elo.push_back(a); ehi.push_back(b);}    
    arms.assign(2*n,{});
    for(int i=0;i<n;i++){ genArms(i,-1,i,1<<i,0,arms[2*i]); genArms(i,+1,i,1<<i,0,arms[2*i+1]); }
    memset(cnt,0,sizeof cnt); memset(tcount,0,sizeof tcount); mate.assign(2*n,-1); As.clear(); nsys=0;
    dfs(0);
  }
  // exact test (recursive contraction) on list of matchings
  static bool answers(vector<vector<int>> L, vector<int> S){
    if(S.size()==2) return !L.empty();
    if(L.empty()) return false;
    int u=S[0];
    for(size_t k=1;k<S.size();k++){ int v=S[k];
      vector<vector<int>> L2; 
      for(auto&A:L){ if(A[u]==v) continue; vector<int> B=A; int a=A[u], b=A[v]; B[a]=b; B[b]=a; B[u]=B[v]=-1; L2.push_back(B);}    
      sort(L2.begin(),L2.end()); L2.erase(unique(L2.begin(),L2.end()),L2.end());
      vector<int> S2; for(int x:S) if(x!=u&&x!=v) S2.push_back(x);
      if(!answers(L2,S2)) return false; }
    return true;
  }
  bool flexible(){ vector<vector<int>> L(As.begin(),As.end()); vector<int> S; for(int i=0;i<2*n;i++) S.push_back(i); return answers(L,S); }
};
static bool connectedMask(int n, const vector<vector<int>>& adj, int skip){
  int start=-1; for(int i=0;i<n;i++) if(i!=skip){start=i;break;} if(start<0) return true;
  int vis=1<<start; vector<int> st={start};
  while(!st.empty()){int v=st.back(); st.pop_back(); for(int w=0;w<n;w++) if(w!=skip&&adj[v][w]&&!(vis>>w&1)){vis|=1<<w; st.push_back(w);} }
  for(int i=0;i<n;i++) if(i!=skip && !(vis>>i&1)) return false; return true;
}
int main(int argc,char**argv){
  string mode=argv[1];
  if(mode=="fam"){ int P,K; while(scanf("%d %d",&P,&K)==2){ vector<vector<int>> L(K, vector<int>(P)); for(auto&a:L) for(int&x:a) if(scanf("%d",&x)!=1) return 1;
      sort(L.begin(),L.end()); L.erase(unique(L.begin(),L.end()),L.end()); vector<int> S; for(int k=0;k<P;k++) S.push_back(k); printf("%d\n",(int)Checker::answers(L,S)); } return 0; }
  if(mode=="one"){ // one n then edges "ab" pairs as digits
    int n=atoi(argv[2]); vector<pair<int,int>> E; for(int k=3;k<argc;k++){ E.push_back({argv[k][0]-'0',argv[k][1]-'0'}); }
    Checker c; c.build(n,E); printf("systems %lld, matchings %zu, flexible %d\n",c.nsys,c.As.size(),(int)c.flexible()); return 0; }
  if(mode=="all"){ // all rooted eligible graphs of order n: is there a flexible order starting at the root?
    int n=atoi(argv[2]); int ne=n*(n-1)/2; vector<pair<int,int>> all; for(int j=1;j<n;j++) for(int i=0;i<j;i++) all.push_back({i,j});
    set<unsigned> seen; int types=0, good=0; 
    vector<int> perm(n-1);
    for(unsigned code=0; code<(1u<<ne); code++){
      vector<vector<int>> adj(n, vector<int>(n,0)); for(int e=0;e<ne;e++) if(code>>e&1){adj[all[e].first][all[e].second]=adj[all[e].second][all[e].first]=1;}
      if(!connectedMask(n,adj,-1)||!connectedMask(n,adj,0)) continue; int deg0=0; for(int i=1;i<n;i++) deg0+=adj[0][i]; if(deg0==n-1) continue;
      // canonical under permutations fixing 0
      iota(perm.begin(),perm.end(),1); unsigned best=~0u; 
      do{ unsigned c2=0; auto f=[&](int v){return v==0?0:perm[v-1];};
          for(int e=0;e<ne;e++) if(code>>e&1){ int a=f(all[e].first), b=f(all[e].second); if(a>b) swap(a,b); c2|=1u<<(b*(b-1)/2+a);} best=min(best,c2);
      }while(next_permutation(perm.begin(),perm.end()));
      if(seen.count(best)) continue; seen.insert(best); types++;
      // try all orders starting with 0
      iota(perm.begin(),perm.end(),1); bool found=false; long long tried=0;
      do{ auto f=[&](int v){return v==0?0:perm[v-1];}; vector<pair<int,int>> E; for(int e=0;e<ne;e++) if(code>>e&1) E.push_back({f(all[e].first),f(all[e].second)});
          Checker c; c.build(n,E); tried++; if(c.flexible()){found=true;break;}
      }while(next_permutation(perm.begin(),perm.end()));
      if(found) good++; else { printf("NO FLEXIBLE ORDER: n=%d code=%u\n",n,code); }
      if(types%50==0){ fprintf(stderr,"types %d good %d\n",types,good); }
    }
    printf("n=%d rooted eligible types %d, with flexible order from the root %d\n",n,types,good); return 0; }
}
