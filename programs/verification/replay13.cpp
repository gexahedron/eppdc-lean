// Second, independent replay of the finite part of the EPPDC proof.
// C++17 with no third-party dependencies. Run from the certificates directory.
// Unlike the first checker, use labelled exterior matchings at order six,
// explicit walks there, and extend connected unrooted graphs one vertex at a time.
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include <sys/resource.h>
using namespace std;
using U = unsigned;
using M = array<uint8_t,16>;
constexpr int counts[] = {1,1,3,15,105,945,10395};
constexpr int blocks=(counts[6]+63)/64;
using Bits=array<uint64_t,blocks>;
string where;
void insist(bool s){ if(!s) throw runtime_error("failed at "+where); }
int size_of(U p){return __builtin_popcount(p);}
int first(U p){return __builtin_ctz(p);}
U b(int i){return 1u<<i;}
U all(int n){return b(n)-1;}
U e(int i,int j){int x=max(i,j);return b(x*(x-1)/2+min(i,j));}
#define members(i,p) for(U left_##i=(p),i;left_##i!=0 && (i=first(left_##i),true);left_##i&=left_##i-1)
void limit(){if(clock()>22*CLOCKS_PER_SEC)throw runtime_error("incomplete replay, CPU limit");}

// Lexicographic order, choosing the mate of the smallest unmatched element.
int rank_of(const M &m,U s,int k){
    int r=0;
    while(k>1){
        int i=first(s);
        int j=m[i];
        s-=b(i);
        r+=size_of(s&all(j))*counts[--k];
        s-=b(j);
    }
    return r;
}
void enumerate(U free,M &q,vector<M> &out){
    if(!free){out.push_back(q);return;}
    int u=first(free);free^=b(u);
    members(v,free){q[u]=v;q[v]=u;enumerate(free^b(v),q,out);}
}
vector<Bits> walks[7];
void prepare(int k){
    where="direct matching walk";
    M m={};
    vector<M> list;
    enumerate(all(2*k),m,list);
    insist(list.size()==counts[k]);
    walks[k].resize(list.size(),Bits{});
    for(int i=0;i<list.size();i++){
        insist(rank_of(list[i],all(2*k),k)==i);
        for(int j=0;j<list.size();j++){
            int u=0,steps=0;
            do{u=list[i][list[j][u]];steps++;}while(u!=0);
            if(steps==k)walks[k][i][j/64]|=1ull<<(j%64);
        }
    }
}
void covers(const vector<M>& rows,U s,int k){
    insist(!rows.empty());
    if(k<=6){
        Bits hit={};
        int words=(counts[k]+63)/64;
        for(auto& row:rows){
            const auto& z=walks[k][rank_of(row,s,k)];
            for(int w=0;w<words;w++)hit[w]|=z[w];
        }
        int total=0;
        for(int w=0;w<words;w++)total+=__builtin_popcountll(hit[w]);
        insist(total==counts[k]);
        return;
    }
    int u=first(s);
    vector<M> rec;
    rec.reserve(rows.size());
    members(v,s^b(u)){
        rec.clear();
        for(auto p:rows)if(p[u]!=v){
            int a=p[u],d=p[v];p[a]=d;p[d]=a;
            rec.push_back(p);
        }
        covers(rec,s^b(u)^b(v),k-1);
    }
}
enum Mode{normal,leaves,doubled,marked};
M parse(const string& line,int n,U G,Mode mode){
    M m{};
    istringstream in(line);
    vector<vector<int>> ends(n);
    int edges[8][8]={};
    for(int i=0;i<2*n;i++){
        int r=i/2;
        string w;in>>w;
        insist(!w.empty()&&w.front()=='0'+r);
        bool plus=(i%2!=0);
        if(mode>=doubled && !r){
            plus=true;
            insist(w.size()>1);
            if(mode==marked&&!i)insist(w[1]=='0'+n-1);
        }
        U seen=0;int last=-1;
        for(char z:w){
            int a=z-'0';
            insist(a>=0&&a<n&&!(seen&b(a)));
            seen|=b(a);
            if(last!=-1){
                insist(plus?a>r:a<r);
                edges[a][last]++;
                edges[last][a]++;
            }
            last=a;
        }
        if(mode==leaves&&r>=n-2)insist(last==r||last<n-2);
        ends[last].push_back(i);
    }
    string excess;insist(!(in>>excess));
    for(int i=0;i<n;i++){
        insist(ends[i].size()==2);
        int a=ends[i][0],d=ends[i][1];m[a]=d;m[d]=a;
        for(int j=0;j<i;j++)insist(edges[i][j]==(G&e(i,j)?2:0));
    }
    return m;
}

// Test the three inductive alternatives directly in vertex lists.
struct Graph{
    U adj[8]={};
    int n;
    U V;
    Graph(int order,U G):n(order),V(all(order)){
        for(int i=1;i<n;i++)for(int j=0;j<i;j++)if(G&e(i,j)){
            adj[i]|=b(j);adj[j]|=b(i);
        }
    }
    bool conn(U s)const{
        if(!s)return false;
        U q=b(first(s));
        while(q){
            int u=first(q);
            s&=~b(u);
            q=(q|adj[u])&s;
        }
        return !s;
    }
    bool good(U s,int i)const{
        return (s&b(i)) && (s&~(adj[i]|b(i))) && conn(s^b(i)) && conn(s);
    }
    bool tree(U s)const{
        int d=0;
        members(u,s)d+=size_of(adj[u]&s);
        return d==2*(size_of(s)-1)&&conn(s);
    }
    bool reduced()const{
        if(n<7)return false;
        // Put a before b. Test each orientation separately.
        members(a,V^1){
            members(t,adj[a]){
                U s=V^b(a)^b(t);
                if(!conn(s))continue;
                U left=adj[a]&~adj[t]&s,right=adj[t]&~adj[a]&s;
                U common=s&adj[a]&adj[t];
                if(!left)continue;
                if(!t){
                    members(z,s)if(good(s,z)&&(!common || ((left|right)&b(z))))return true;
                }else if(good(s,0)){
                    if(common<=1 || (size_of(common)==1&&right))return true;
                }
            }
        }
        // Split into prefix and appended interval.
        for(U R=2;R<V;R+=2){
            U s=V^R;
            if(size_of(s)<3||size_of(R)<2||!conn(R))continue;
            bool small=size_of(s)<5;
            if(small?!(tree(s)&&size_of(adj[0]&s)==1):!good(s,0))continue;
            U possible=0,ok=0;
            members(h,s){
                if(!(adj[h]&R))continue;
                possible|=b(h);
                if(size_of(R)<4 ? tree(R)&&size_of(R&adj[h])==1 : good(R|b(h),h)){
                    ok|=b(h);
                    if(small&&h&&size_of(s&adj[h])==1)return true;
                }
            }
            if(possible!=1)possible&=~1u;
            if(possible&&!(possible&~ok))return true;
        }
        return false;
    }
};
// Labelled coverage via full permutations of each witness, optionally
// fixing a prefix and/or suffix of marked vertices.
void orbit(vector<bool>& table,int n,U G,int lo,int hi){
    int p[8];iota(p,p+n,0);
    vector<pair<int,int>> edges;
    for(int i=1;i<n;i++)for(int j=0;j<i;j++)if(G&e(i,j))edges.emplace_back(i,j);
    do{
        U h=0;
        for(auto [i,j]:edges)h|=e(p[i],p[j]);
        table[h]=true;
    }while(next_permutation(p+lo,p+hi));
}
vector<vector<bool>> read(const string& filename,Mode mode){
    vector<vector<bool>> valid(9);
    ifstream f(filename);where=filename;insist(bool(f));
    U G,r;int n,blocks_read=0,total=0;
    for(string line;getline(f,line);){
        if(line.empty())continue;
        where=filename+" header "+to_string(blocks_read+1);
        istringstream h(line);insist(bool(h>>n>>G>>r));
        insist(n>=5&&n<=8&&r&&G<b(n*(n-1)/2));
        if(valid[n].empty())valid[n].resize(b(n*(n-1)/2));
        if(mode==leaves){
            Graph g(n,G);
            insist(size_of(g.adj[n-1])==1&&g.adj[n-1]==g.adj[n-2]);
        }
        vector<M> rows;
        for(int i=0;i<r;i++){
            insist(bool(getline(f,line)));
            rows.push_back(parse(line,n,G,mode));
        }
        covers(rows,all(2*n),n);
        orbit(valid[n],n,G,1,n-(mode==leaves?2:(mode==marked?1:0)));
        total+=r;blocks_read++;
        limit();
    }
    insist(f.eof()&&blocks_read);
    cout<<filename<<" checked "<<blocks_read<<" records, "<<total<<" rows\n";
    return valid;
}
// Every connected simple H of order k>1 has a vertex whose deletion
// leaves H connected. Generate representatives by adding this last vertex.
vector<U> connected_reps(int k){
    if(k==1)return {0};
    auto old=connected_reps(k-1);
    vector<bool> seen(b(k*(k-1)/2));
    vector<U> answer;
    for(U H:old){
        for(U D=1;D<=all(k-1);D++){
            U m=H|(D<<((k-1)*(k-2)/2));
            if(!seen[m]){answer.push_back(m);orbit(seen,k,m,0,k);}
        }
    }
    limit();return answer;
}
void root_census(int n){
    auto T=read("roots"+to_string(n)+"_13.txt",normal);
    insist(!T[n].empty());
    int passed=0,reduced=0;
    for(U H:connected_reps(n-1)){
        U m=0;
        for(int i=1;i<n-1;i++)for(int j=0;j<i;j++)
            if(H&e(i,j))m|=e(i+1,j+1);
        for(U D=1;D<all(n-1);D++){
            U G=m;members(i,D)G|=e(i+1,0);
            if(T[n][G])passed++;
            else if(Graph(n,G).reduced())reduced++;
            else throw runtime_error("uncovered graph "+to_string(G));
        }
    }
    cout<<"  every neighborhood without symmetry reduction: "<<passed<<" explicit, "
        <<reduced<<" inductive\n";
}
void local(){
    auto A=read("rootunits13.txt",leaves);
    for(int n=5;n<=7;n++){
        int v=n-3;
        insist(!A[n].empty());
        int count=0;
        for(U H=0;H<b((v+1)*v/2);H++){
            Graph g(v+1,H);
            if(size_of(g.adj[0])<2||size_of(g.adj[v])<2||!g.conn(all(v))||!g.conn(all(v)^1))continue;
            insist(A[n][H|e(n-1,v)|e(n-2,v)]);count++;
        }
        cout<<"  labelled temporary-leaf graphs of order "<<n<<": "<<count<<"\n";
    }
    auto D=read("doublefour13.txt",doubled);
    insist(!D[5].empty());
    for(U H=0;H<1024;H++){
        Graph g(5,H);
        if(size_of(g.adj[0])>=2&&g.conn(30))insist(D[5][H]);
    }
    auto E=read("mark_verified13.txt",marked);
    insist(!E[6].empty());
    for(auto del:{e(1,2),e(1,2)|e(1,3),e(1,2)|e(3,4)})
        insist(E[6][all(15)^del]);
}
int main(){
    try{
        for(int k=5;k<=6;k++)prepare(k);
        for(int n=5;n<=8;n++)root_census(n);
        local();limit();
        rusage r;
        getrusage(RUSAGE_SELF,&r);
        cout<<"PASS direct replay, CPU "<<double(clock())/CLOCKS_PER_SEC<<" s, maxrss "
            <<r.ru_maxrss<<" (system units)\n";
    }catch(const exception& x){
        cerr<<"FAIL "<<x.what()<<"\n";return 1;
    }
}
