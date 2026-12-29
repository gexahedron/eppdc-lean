// reads blocks "k" + k matchings on S ports; prints 1 if the list is flexible (contraction test)
#include <cstdio>
#include <fstream>
#include <sstream>
#include <vector>
#include <algorithm>
#include <string>
using namespace std; typedef vector<vector<signed char>> LL;
bool ans(const LL&L,vector<int> T){ if(L.empty())return false; if(T.size()==2)return true; int u=T[0]; for(size_t k=1;k<T.size();k++){int v=T[k];LL M;for(auto&A:L){if(A[u]==v)continue;auto B=A;int a=A[u],b=A[v];B[a]=b;B[b]=a;B[u]=B[v]=-1;M.push_back(B);}sort(M.begin(),M.end());M.erase(unique(M.begin(),M.end()),M.end());vector<int>R;for(int x:T)if(x!=u&&x!=v)R.push_back(x);if(!ans(M,R))return false;}return true;}
int main(int c,char**a){ifstream f(a[1]);string s;while(getline(f,s)){int k=stoi(s);LL L;for(int i=0;i<k;i++){getline(f,s);istringstream q(s);vector<signed char>r;int x;while(q>>x)r.push_back(x);L.push_back(r);}vector<int>T;for(size_t i=0;i<L[0].size();i++)T.push_back(i);printf("%d\n",(int)ans(L,T));}}
