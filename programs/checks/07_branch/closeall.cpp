// Exact flexibility test.  stdin: number of instances T; each instance: P (ports), K (matchings), then K
// lines of P mates.  stdout: one line per instance, "1" if every perfect matching of the P ports is closed
// by some listed matching, otherwise "0 m0 m1 ..." with an unanswered exterior matching.
#include <cstdio>
#include <vector>
#include <algorithm>
using namespace std;
typedef vector<signed char> V;
static bool rec(vector<V> L, vector<int> S, vector<int>& M){
  int u=S[0];
  if(S.size()==2){ if(!L.empty()) return true; M[S[0]]=S[1]; M[S[1]]=S[0]; return false; }
  if(L.empty()){ for(size_t i=0;i<S.size();i+=2){M[S[i]]=S[i+1];M[S[i+1]]=S[i];} return false; }
  for(size_t k=1;k<S.size();k++){ int v=S[k]; vector<V> N;
    for(auto&A:L){ if(A[u]==v) continue; V B=A; int a=A[u],b=A[v]; B[a]=b;B[b]=a;B[u]=B[v]=-1; N.push_back(B);}
    sort(N.begin(),N.end()); N.erase(unique(N.begin(),N.end()),N.end());
    vector<int> T; for(int x:S) if(x!=u&&x!=v) T.push_back(x);
    if(!rec(N,T,M)){ M[u]=v;M[v]=u; return false; } }
  return true; }
int main(){ int T; if(scanf("%d",&T)!=1) return 1;
  while(T--){ int P,K; if(scanf("%d %d",&P,&K)!=2) return 1; vector<V> L(K,V(P));
    for(auto&A:L) for(int i=0;i<P;i++){ int x; if(scanf("%d",&x)!=1) return 1; A[i]=x; }
    vector<int> S,M(P,-1); for(int i=0;i<P;i++) S.push_back(i);
    if(rec(L,S,M)) puts("1"); else { printf("0"); for(int x:M) printf(" %d",x); puts(""); } } }
