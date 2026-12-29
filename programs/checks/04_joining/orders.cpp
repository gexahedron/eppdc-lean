// Exhaustive tests of lem:greatest, lem:substitute, lem:extreme on ordered graphs with at most N vertices
// (N = argv[1], default 6).  Uses the class Checker of ../flex.cpp for systems and the exact flexibility test.
// Build and run:  c++ -O2 -std=c++17 -o orders orders.cpp && nice -n 19 ./orders 6
#define main flex_main
#include "../flex.cpp"
#undef main
#include <map>
typedef vector<pair<int,int>> EL;
static int idx(int a,int b){ if(a>b) swap(a,b); return b*(b-1)/2+a; }
static EL edgesOf(int n,unsigned c){ EL E; for(int b=1;b<n;b++) for(int a=0;a<b;a++) if(c>>idx(a,b)&1) E.push_back({a,b}); return E; }
static unsigned codeOf(const EL&E){ unsigned c=0; for(auto&e:E) c|=1u<<idx(e.first,e.second); return c; }
// flexibility of the set of systems whose arm at start s (or no start, s=-1) is nontrivial
static bool flexReq(int n,unsigned c,int s){
  Checker k; EL E=edgesOf(n,c);
  k.n=n; k.build(n,E);
  if(s<0) return k.flexible();
  // rebuild with the trivial arm at s removed (the trivial arm is generated first)
  k.arms[s].erase(k.arms[s].begin()); k.As.clear(); k.nsys=0; k.mate.assign(2*n,-1);
  memset(k.cnt,0,sizeof k.cnt); memset(k.tcount,0,sizeof k.tcount); k.dfs(0); return k.flexible();
}
int main(int argc,char**argv){
  int N=argc>1?atoi(argv[1]):6;
  // At order N the flexibility is computed on demand (memo): hypotheses need only orders < N, except for the
  // trivial splits with a one-vertex piece, where hypothesis and conclusion coincide and which are skipped.
  struct Memo { int n; bool lazy; vector<signed char> v; long long calls=0;
    bool operator[](unsigned c){ if(v[c]<0){ v[c]=flexReq(n,c,-1); calls++; } return v[c]; }
    size_t size()const{return v.size();} void assign(size_t k,int){ v.assign(k,-1);} };
  vector<Memo> F(N+1);
  for(int n=1;n<=N;n++){ F[n].n=n; F[n].assign(1u<<(n*(n-1)/2),0); int g=0;
    if(n==N && N>5){ printf("n=%d: on demand\n",n); continue; }
    for(unsigned c=0;c<F[n].size();c++){ g+=F[n][c]; }
    printf("n=%d: %zu ordered graphs, %d flexible\n",n,F[n].size(),g); fflush(stdout); }
  long long hyp=0,bad=0;
  for(int n=2;n<=N;n++) for(unsigned c=0;c<F[n].size();c++) for(int d=2;d<n;d++){ // D={0..d-1}, R={d..n-1}
    EL E=edgesOf(n,c),A,B; int h=-1; for(auto&e:E) if(e.first<d&&e.second>=d) h=max(h,e.first);
    if(h<0) continue;
    for(auto&e:E){ if(e.second<d) A.push_back(e);
      else if(e.first>=d) B.push_back({e.first-d+1,e.second-d+1}); else if(e.first==h) B.push_back({0,e.second-d+1}); }
    if(!F[d][codeOf(A)]||!F[n-d+1][codeOf(B)]) continue;
    hyp++; if(!F[n][c]){ bad++; printf("greatest FAILS n=%d code=%u d=%d\n",n,c,d);} }
  printf("lem:greatest: %lld instances satisfy the hypotheses, %lld fail\n",hyp,bad);
  fflush(stdout); hyp=bad=0;
  for(int a=2;a<=N;a++) for(int b=2;a+b-1<=N;b++) for(unsigned c=0;c<F[a].size();c++) if(F[a][c])
    for(unsigned k=0;k<F[b].size();k++) if(F[b][k]) for(int v=0;v<a;v++) for(int w=0;w<b;w++){
      auto f=[&](int x){ return x<v?x:x==v?v+w:x+b-1; };
      EL E; for(auto&e:edgesOf(a,c)) E.push_back({f(e.first),f(e.second)});
      for(auto&e:edgesOf(b,k)) E.push_back({v+e.first,v+e.second});
      hyp++; if(!F[a+b-1][codeOf(E)]){ bad++; printf("substitute FAILS a=%d c=%u v=%d b=%d k=%u w=%d\n",a,c,v,b,k,w);} }
  printf("lem:substitute: %lld instances satisfy the hypotheses, %lld fail\n",hyp,bad);
  fflush(stdout); hyp=bad=0; long long plain=0,plainbad=0;
  for(int n=1;n<N;n++) for(unsigned c=0;c<F[n].size();c++) if(F[n][c]) for(int t=0;t<n;t++) for(int side=0;side<2;side++){
    // side 0: r immediately after t, t^- nontrivial; side 1: r immediately before t, t^+ nontrivial
    int r=side?t:t+1; auto f=[&](int x){ return x<r?x:x+1; };
    EL E; for(auto&e:edgesOf(n,c)) E.push_back({f(e.first),f(e.second)}); E.push_back({min(f(t),r),max(f(t),r)});
    unsigned c2=codeOf(E);
    if(!flexReq(n,c,2*t+side)){ plain++; plainbad+=!F[n+1][c2]; continue; }
    hyp++; if(!F[n+1][c2]||!flexReq(n+1,c2,2*r+side)){ bad++; printf("extreme FAILS n=%d c=%u t=%d side=%d\n",n,c,t,side);} }
  printf("lem:extreme: %lld instances satisfy the hypotheses, %lld fail\n",hyp,bad);
  printf("  (flexible order, but not with the nontrivial arm: %lld instances, conclusion false for %lld)\n",plain,plainbad);
}
