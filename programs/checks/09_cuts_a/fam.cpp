// Search for flexible families of systems (definitions of framework_core.tex).
// Each input line:  <kind> <n> <mark> <seed> <excl> <edges...>      vertices 0..n-1 in their order
//   kind S : ordinary systems; ports 2i = i^-, 2i+1 = i^+.
//   kind D : double systems: vertex 0 has the two positive starts F = port 0 and G = port 1, both nontrivial.
//   mark (kind D) 0 none, 1 F visits n-1, 2 F and G both begin with the edge 0,n-1.
//   mark (kind S) 0 none, 1 the arm at 0^+ is nontrivial.
//   excl : "-" or "p,q": only exterior matchings that do not contain the pair {p,q} have to be closed.
// Output: "NO" (all systems enumerated, some exterior matching is closed by none), or
//   "YES k" and k systems, one per line, as 2n words, which together close all required exterior matchings.
// "GAVEUP" if the node limit was exhausted without a decision.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <iostream>
#include <sstream>
#include <algorithm>
#include <random>
#include <map>
using namespace std;
typedef vector<signed char> Mat;
static map<int,vector<Mat>> cache;
static void gen(int N, Mat& m, vector<Mat>& out){ int p=0; while(p<N&&m[p]>=0)p++; if(p==N){out.push_back(m);return;}
  for(int q=p+1;q<N;q++) if(m[q]<0){m[p]=q;m[q]=p;gen(N,m,out);m[p]=m[q]=-1;} }
static const vector<Mat>& mats(int N){ auto it=cache.find(N); if(it!=cache.end()) return it->second; Mat m(N,-1); vector<Mat> o; gen(N,m,o); return cache[N]=o; }
struct Arm{ unsigned em; int term; string w; };
int n,mark; char kind; int adj[8][8],eid[8][8],ne,elo[32],ehi[32];
vector<Arm> arms[16]; int cnt[32],tc[8],tf[8]; Mat mate; const Arm* cur[16];
vector<Mat> open_; vector<string> kept; long long nodes,limitN; bool done_; int N;
bool closes(const Mat&A,const Mat&M){ int p=0,c=0; do{ p=M[(int)A[p]]; c+=2; }while(p); return c==N; }
int org(int s){return s/2;} int sgn(int s){ if(kind=='D'&&s<2) return 1; return s&1?1:-1; }
void ga(int s,int v,int vis,unsigned em,string w){ int i=org(s);
  bool ok=true;
  if(kind=='D'&&s<2){ if(w.size()==1) ok=false; if(mark==1&&s==0&&!(vis>>(n-1)&1)) ok=false; if(mark==2&&(w.size()<2||w[1]!='0'+n-1)) ok=false; }
  if(kind=='S'&&mark==1&&s==1&&w.size()==1) ok=false;
  if(ok) arms[s].push_back({em,v,w});
  for(int u=0;u<n;u++) if(adj[v][u]&&!(vis>>u&1)){ if(sgn(s)>0?u<=i:u>=i) continue; ga(s,u,vis|1<<u,em|1u<<eid[v][u],w+char('0'+u)); } }
void dfs(int s){ if(done_) return; if(++nodes>limitN) return;
  if(s==N){ vector<Mat> r; for(auto&M:open_) if(!closes(mate,M)) r.push_back(M);
    if(r.size()<open_.size()){ open_.swap(r); string o; for(int k=0;k<N;k++) o+=cur[k]->w+" "; kept.push_back(o); if(open_.empty()) done_=true; } return; }
  for(const Arm&a:arms[s]){ if(tc[a.term]==2) continue; unsigned em=a.em; bool ok=true; for(int e=0;e<ne;e++) if((em>>e&1)&&cnt[e]==2){ok=false;break;} if(!ok) continue;
    for(int e=0;e<ne;e++) cnt[e]+=em>>e&1; int t=a.term,old=tf[t]; if(++tc[t]==1) tf[t]=s; else {mate[s]=tf[t];mate[(int)tf[t]]=s;} cur[s]=&a;
    bool fe=true; for(int e=0;e<ne&&fe;e++) if(cnt[e]<2){ int av=0; for(int q=s+1;q<N;q++) if(sgn(q)>0?org(q)<=elo[e]:org(q)>=ehi[e]) av++; if(av<2-cnt[e]) fe=false; }
    if(fe) dfs(s+1);
    if(tc[t]==1) tf[t]=old; tc[t]--; for(int e=0;e<ne;e++) cnt[e]-=em>>e&1; if(done_||nodes>limitN) return; } }
int main(int argc,char**argv){ long long budget=argc>1?atoll(argv[1]):400000000LL; string line; while(getline(cin,line)){ istringstream is(line); string ex,e; long seed; is>>kind>>n>>mark>>seed>>ex; memset(adj,0,sizeof adj); ne=0;
  while(is>>e){int a=e[0]-'0',b=e[1]-'0'; if(a>b)swap(a,b); adj[a][b]=adj[b][a]=1; eid[a][b]=eid[b][a]=ne; elo[ne]=a;ehi[ne++]=b;}
  N=2*n; mt19937 rng(seed); for(int s=0;s<16;s++) arms[s].clear(); for(int s=0;s<N;s++) ga(s,org(s),1<<org(s),0,string(1,'0'+org(s)));
  open_=mats(N); if(ex!="-"){ int p,q; sscanf(ex.c_str(),"%d,%d",&p,&q); vector<Mat> r; for(auto&M:open_) if(M[p]!=q) r.push_back(M); open_.swap(r);}
  kept.clear(); done_=false; string res="GAVEUP"; limitN=2000; long long tot=0;
  while(tot<budget){ for(int s=0;s<N;s++) shuffle(arms[s].begin(),arms[s].end(),rng); memset(cnt,0,sizeof cnt);memset(tc,0,sizeof tc); mate.assign(N,-1); nodes=0; dfs(0); tot+=nodes;
    if(done_){res="YES";break;} if(nodes<=limitN){res="NO";break;} limitN=limitN*5/4+1; }
  if(res=="YES"){ printf("YES %zu\n",kept.size()); for(auto&k:kept) printf("%s\n",k.c_str()); } else printf("%s\n",res.c_str());
  fflush(stdout);} }
