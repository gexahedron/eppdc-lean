// Certificates for flexible orders from the root (see README.md in this folder).
// usage: certs n maxA seed   -> one line per eligible connected rooted type of order n:
//   code k A_1 W_1 ... A_k W_k      (numbers in hexadecimal, encodings as in Checker.lean)
// The graph `code` is the representative relabelled so that 0 < 1 < ... < n-1 is the flexible order.
// usage: certs n maxA seed code px qx : one graph in its natural order, all matchings without the
//   pair of start numbers px, qx (px = -1: all matchings); optional further argument: free start.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <map>
#include <set>
#include <string>
#include <algorithm>
#include <numeric>
#include <random>
using namespace std;
typedef vector<int> VI;
static mt19937 rng;
static int n, freeStart=-1;
static int idx(int a,int b){ if(a>b) swap(a,b); return b*(b-1)/2+a; }
struct Arm{ int em; VI w; };
static vector<VI> Ms;
static void genM(VI&m,int px,int qx){
  int i=0; while(i<2*n&&m[i]>=0) i++;
  if(i==2*n){ if(px>=0&&m[px]==qx) return; Ms.push_back(m); return; }
  for(int j=i+1;j<2*n;j++) if(m[j]<0){ m[i]=j;m[j]=i; genM(m,px,qx); m[i]=m[j]=-1; }
}
static bool closes(const VI&A,const VI&M){ int x=0,c=0; do{ x=M[A[x]]; c++; }while(x); return c==n; }
struct Sys{ VI A; vector<VI> w; vector<bool> cov; };
struct Search{
  int code; vector<vector<Arm>> arms; map<VI,vector<VI>> found; int cnt[32],tc[16],tf[16]; VI mate; vector<int> cur;
  long nodes; VI order; int lim;
  void gen(int s,VI&w,int vis,int em,vector<Arm>&out){
    out.push_back({em,w}); int i=s/2,v=w.back();
    for(int x=0;x<n;x++) if(!(vis>>x&1)&&(code>>idx(v,x)&1)){
      if(s!=freeStart){ if((s&1)&&x<i) continue; if(!(s&1)&&x>i) continue; }
      w.push_back(x); gen(s,w,vis|1<<x,em|1<<idx(v,x),out); w.pop_back(); }
  }
  void init(int c){ code=c; arms.assign(2*n,{}); for(int s=0;s<2*n;s++){ VI w={s/2}; gen(s,w,1<<(s/2),0,arms[s]); } found.clear(); }
  void dfs(int k){
    if(lim<=0||nodes<=0) return; nodes--;
    int m=n*(n-1)/2;
    if(k==2*n){ for(int e=0;e<m;e++) if((code>>e&1)&&cnt[e]!=2) return; lim--; if(!found.count(mate)){ vector<VI> W; for(int s=0;s<2*n;s++) W.push_back(arms[s][cur[s]].w); found[mate]=W; } return; }
    int s=order[k];
    int na=arms[s].size(), off=rng()%na, step; do step=1+rng()%na; while(gcd(step,na)!=1);
    for(int q=0;q<na;q++){ int ai=(off+(long)q*step)%na; const Arm&a=arms[s][ai]; int t=a.w.back();
      if(tc[t]==2) continue; bool ok=true; for(int e=0;e<m;e++) if((a.em>>e&1)&&cnt[e]==2){ok=false;break;} if(!ok) continue;
      for(int e=0;e<m;e++) if(a.em>>e&1) cnt[e]++;
      int old=tf[t]; tc[t]++; if(tc[t]==1) tf[t]=s; else {mate[s]=tf[t];mate[tf[t]]=s;} cur[s]=ai;
      bool feas=true;
      for(int v=1,e=0;v<n&&feas;v++) for(int u=0;u<v;u++,e++) if((code>>e&1)&&cnt[e]<2){ int need=2-cnt[e],av=0;
        for(int k2=k+1;k2<2*n&&av<need;k2++){ int s2=order[k2],i=s2/2; if(s2==freeStart||((s2&1)?i<=u:i>=v)) av++; } if(av<need){feas=false;break;} }
      if(feas) dfs(k+1);
      if(tc[t]==2){mate[tf[t]]=-1;mate[s]=-1;} else tf[t]=old; tc[t]--;
      for(int e=0;e<m;e++) if(a.em>>e&1) cnt[e]--;
      if(lim<=0||nodes<=0) return; }
  }
  void round(int l,long nd){ memset(cnt,0,sizeof cnt);memset(tc,0,sizeof tc);mate.assign(2*n,-1);cur.assign(2*n,0);order.resize(2*n);iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),rng);
    // starts with long arms first
    stable_sort(order.begin(),order.end(),[&](int a,int b){return arms[a].size()>arms[b].size();}); lim=l;nodes=nd;dfs(0); }
};
static bool certify(int code,int rounds,size_t maxA,vector<Sys>&best){
  Search S; S.init(code); vector<Sys> all; vector<bool> un(Ms.size(),false); size_t nc=0; set<VI> done;
  size_t lastgain=0,lastnew=0;
  for(int r=0;r<rounds&&all.size()<maxA;r++){ S.round(3,20000);
    for(auto&kv:S.found) { if(done.count(kv.first)) continue; done.insert(kv.first); Sys x; x.A=kv.first;x.w=kv.second;x.cov.resize(Ms.size()); for(size_t i=0;i<Ms.size();i++){ bool c=closes(x.A,Ms[i]); x.cov[i]=c; if(c&&!un[i]){un[i]=true;nc++;lastgain=r;} } all.push_back(x); lastnew=r;} S.found.clear();
    if(nc<Ms.size()&&r>lastgain+400) break;
    if(r>lastnew+300) break;
  }
  if(nc<Ms.size()) return false;
  size_t bestk=1e9;
  for(int tr=0;tr<30;tr++){ vector<bool> cov(Ms.size(),false); size_t c=0; vector<int> pick;
    while(c<Ms.size()){ int bi=-1; size_t bg=0; vector<int> ties; for(size_t i=0;i<all.size();i++){ size_t g=0; for(size_t j=0;j<Ms.size();j++) if(all[i].cov[j]&&!cov[j]) g++; if(g>bg){bg=g;ties.clear();} if(g==bg&&g) ties.push_back(i);} bi=ties[rng()%ties.size()]; pick.push_back(bi); for(size_t j=0;j<Ms.size();j++) if(all[bi].cov[j]&&!cov[j]){cov[j]=true;c++;} }
    if(pick.size()<bestk){bestk=pick.size();best.clear();for(int i:pick) best.push_back(all[i]);}
    if(n>=6&&tr>=1) break; }
  return true;
}
static void out(int code,const vector<Sys>&c){
  printf("%x %zu",code,c.size());
  for(auto&s:c){ string a,w; for(int i=2*n-1;i>=0;i--){char b[4];snprintf(b,4,"%02x",8*s.A[i]);a+=b;}
    string bits; for(int i=2*n-1;i>=0;i--){ bits+="111"; for(int j=(int)s.w[i].size()-1;j>=0;j--) for(int k=2;k>=0;k--) bits+=((s.w[i][j]+1)>>k&1)?'1':'0'; }
    while(bits.size()%4) bits="0"+bits; for(size_t i=0;i<bits.size();i+=4){int v=0;for(int k=0;k<4;k++)v=2*v+(bits[i+k]-'0'); char b[3];snprintf(b,3,"%x",v);w+=b;}
    printf(" %s %s",a.c_str(),w.c_str()); }
  printf("\n"); fflush(stdout);
}
static bool conn(int code,int skip){ int st=skip==0?1:0,vis=1<<st; for(int r=0;r<n;r++) for(int v=0;v<n;v++) if(vis>>v&1) for(int x=0;x<n;x++) if(x!=v&&x!=skip&&(code>>idx(v,x)&1)) vis|=1<<x; int full=(1<<n)-1; if(skip>=0) full&=~(1<<skip); return vis==full; }
static int img(int code,const VI&f){ int c=0; for(int v=1,e=0;v<n;v++) for(int u=0;u<v;u++,e++) if(code>>e&1) c|=1<<idx(f[u],f[v]); return c; }
int main(int argc,char**argv){
  n=atoi(argv[1]); size_t maxA=atoi(argv[2]); rng.seed(atoi(argv[3]));
  VI m(2*n,-1); int px=-1,qx=-1; if(argc>6){px=atoi(argv[5]);qx=atoi(argv[6]);} if(argc>7) freeStart=atoi(argv[7]); genM(m,px,qx);
  if(argc>4){ int code=strtol(argv[4],0,16); vector<Sys> b; if(!certify(code,20000,maxA,b)){fprintf(stderr,"not flexible\n");return 1;} out(code,b); return 0; }
  int skip=getenv("SKIP")?atoi(getenv("SKIP")):0; // number of types already done
  set<int> seen; int types=0,ne=n*(n-1)/2;
  for(int code=0;code<(1<<ne);code++){ int d=0; for(int i=1;i<n;i++) d+=code>>idx(0,i)&1; if(d==n-1||!conn(code,-1)||!conn(code,0)) continue;
    VI f(n); iota(f.begin(),f.end(),0); int best=1<<30; do best=min(best,img(code,f)); while(next_permutation(f.begin()+1,f.end())); if(!seen.insert(best).second) continue; if(++types<=skip) continue;
    vector<VI> P; iota(f.begin(),f.end(),0); do P.push_back(f); while(next_permutation(f.begin()+1,f.end())); shuffle(P.begin(),P.end(),rng);
    bool ok=false; set<int> tried; int k=0; for(auto&p:P){ int c=img(code,p); if(!tried.insert(c).second) continue; k++; vector<Sys> b; if(certify(c,20000,maxA,b)){ out(c,b); fprintf(stderr,"type %d code %x order %d size %zu\n",types,c,k,b.size()); ok=true; break; } }
    if(!ok) fprintf(stderr,"FAILED code %x\n",code); }
  fprintf(stderr,"types %d\n",types); }
