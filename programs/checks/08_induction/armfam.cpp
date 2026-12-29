// Exhaustive test of flexibility for a general list of starts.
// usage: ./armfam n "01 12 ..." "0+! 0+! 1- 1+ ..." ; vertices are the digits 0..n-1 in natural order.
// A start is <vertex><sign>, followed by flags: '!' = arm must be nontrivial; '@k' = arm must visit vertex k;
// '>k' = second vertex of the arm must be k; '~k' = arm may in addition visit vertex k (relaxed sign condition).
// Prints: number of families, number of terminal matchings, flexible 0/1.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <set>
#include <string>
#include <sstream>
#include <algorithm>
using namespace std;
typedef unsigned long long u64;
struct Arm{u64 e;int t;};
int n,m,eid[10][10]; vector<vector<Arm>> arms; int S;
struct St{int v,s;bool nt;int must,second,relax;}; vector<St> st;
void gen(int i,int v,int vis,u64 em,int second,vector<Arm>&out){
  const St&q=st[i]; bool triv=(v==q.v);
  if(!(q.nt&&triv)&&!(q.must>=0&&!(vis>>q.must&1))&&!(q.second>=0&&second!=q.second)) out.push_back({em,v});
  for(int w=0;w<n;w++) if(eid[v][w]>=0&&!(vis>>w&1)){
    bool ok=(q.s>0)?w>q.v:w<q.v; if(w==q.relax) ok=true; if(!ok) continue;
    gen(i,w,vis|1<<w,em|1ULL<<eid[v][w],second<0?w:second,out);}
}
int cnt[45],tc[10],tf[10]; vector<int> mate; set<vector<int>> As; long long nf=0; vector<vector<int>> avail;
void dfs(int s){
  if(s==S){ for(int e=0;e<m;e++) if(cnt[e]!=2) return; nf++; As.insert(mate); return; }
  for(int e=0;e<m;e++) if(2-cnt[e]>avail[s][e]) return;
  for(auto&a:arms[s]){ if(tc[a.t]==2) continue; bool ok=true; for(u64 x=a.e;x;x&=x-1) if(cnt[__builtin_ctzll(x)]==2){ok=false;break;} if(!ok) continue;
    for(u64 x=a.e;x;x&=x-1) cnt[__builtin_ctzll(x)]++;
    int old=tf[a.t]; tc[a.t]++; if(tc[a.t]==1) tf[a.t]=s; else {mate[s]=old;mate[old]=s;}
    dfs(s+1);
    if(tc[a.t]==2) mate[s]=mate[old]=-1; else tf[a.t]=old; tc[a.t]--;
    for(u64 x=a.e;x;x&=x-1) cnt[__builtin_ctzll(x)]--; }
}
bool answers(vector<vector<int>> L, vector<int> T){
  if(L.empty()) return false; if(T.size()==2) return true; int u=T[0];
  for(size_t k=1;k<T.size();k++){int v=T[k]; vector<vector<int>> L2; for(auto&A:L){ if(A[u]==v) continue; auto B=A; int a=A[u],b=A[v]; B[a]=b;B[b]=a;B[u]=B[v]=-1; L2.push_back(B);} 
    sort(L2.begin(),L2.end()); L2.erase(unique(L2.begin(),L2.end()),L2.end()); vector<int> T2; for(int x:T) if(x!=u&&x!=v) T2.push_back(x); if(!answers(L2,T2)) return false;}
  return true;}
int main(int c,char**a){ n=atoi(a[1]); memset(eid,-1,sizeof eid); m=0; {istringstream s(a[2]);string w;while(s>>w){int x=w[0]-'0',y=w[1]-'0';eid[x][y]=eid[y][x]=m++;}}
  {istringstream s(a[3]);string w;while(s>>w){St q{w[0]-'0',w[1]=='+'?1:-1,false,-1,-1,-1};for(size_t i=2;i<w.size();i++){if(w[i]=='!')q.nt=true;else if(w[i]=='@')q.must=w[++i]-'0';else if(w[i]=='>')q.second=w[++i]-'0';else if(w[i]=='~')q.relax=w[++i]-'0';}st.push_back(q);}}
  S=st.size(); arms.resize(S); for(int i=0;i<S;i++) gen(i,st[i].v,1<<st[i].v,0,-1,arms[i]);
  avail.assign(S+1,vector<int>(m,0)); for(int i=S-1;i>=0;i--) for(int e=0;e<m;e++){bool u=false;for(auto&x:arms[i]) if(x.e>>e&1){u=true;break;} avail[i][e]=avail[i+1][e]+u;}
  mate.assign(S,-1); dfs(0); vector<int> T; for(int i=0;i<S;i++)T.push_back(i);
  vector<vector<int>> L(As.begin(),As.end()); printf("%lld %zu %d\n",nf,As.size(),(int)answers(L,T)); }
