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
// modes: ./flexpair pair K  |  ./flexpair kfour K : all D with |V(D)|=K whose natural order is flexible,
// all neighbourhoods of the new vertices that satisfy the hypotheses, exact flexibility test of the result.
int main(int argc,char**argv){
  string mode=argv[1]; int k=atoi(argv[2]); long long stride=argc>3?atoi(argv[3]):1, idx=0; /* optional third argument: test every stride-th instance */ int pairs=k*(k-1)/2; vector<pair<int,int>> all;
  for(int j=1;j<k;j++) for(int i=0;i<j;i++) all.push_back({i,j});
  long long inst[2]={0,0}, bad=0; int flexD=0;
  for(unsigned code=0;code<(1u<<pairs);code++){
    vector<pair<int,int>> ED; for(int e=0;e<pairs;e++) if(code>>e&1) ED.push_back(all[e]);
    { Checker c; c.build(k,ED); if(!c.flexible()) continue; } flexD++;
    for(int Na=0;Na<(1<<k);Na++) for(int Nb=0;Nb<(1<<k);Nb++){
      vector<int> con; for(int v=0;v<k;v++) if((Na|Nb)>>v&1) con.push_back(v); if(con.empty()) continue;
      auto ty=[&](int v){ return (Na>>v&1)+2*(Nb>>v&1); };   // 1: a only, 2: b only, 3: common
      bool exA=Na&~Nb; int last=ty(con.back()); int part=-1;
      if(mode=="pair"){ if(exA&&last!=3) part=0; else if(exA&&(Nb&~Na)&&last==3&&con.size()>=2&&ty(con[con.size()-2])==2) part=1; }
      else if(exA&&last==2) part=0;
      if(part<0) continue; if(idx++%stride) continue;
      vector<pair<int,int>> E=ED; int r=mode=="pair"?2:4; int hi=k+r-1;
      for(int i=0;i<r;i++) for(int j=i+1;j<r;j++) E.push_back({k+i,k+j});
      for(int v=0;v<k;v++){ if(Na>>v&1) E.push_back({v,k}); if(Nb>>v&1) E.push_back({v,hi}); }
      Checker c; c.build(k+r,E); inst[part]++;
      if(!c.flexible()){ bad++; printf("FAIL D=%u Na=%d Nb=%d part %d\n",code,Na,Nb,part+1); }
      if(stride>1){ printf("tested %lld, failures %lld\n",inst[0]+inst[1],bad); } fflush(stdout);
    } }
  printf("%s |D|=%d: flexible D %d, instances (i) %lld (ii) %lld, failures %lld (of %lld instances)\n",mode.c_str(),k,flexD,inst[0],inst[1],bad,idx);
  return bad!=0; }
