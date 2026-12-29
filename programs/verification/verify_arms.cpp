// Independent signed-arm certificate checker.  C++17, no libraries beyond STL.
// Build: c++ -std=c++17 -O3 verify_arms.cpp -o verify_arms
// Run:   verify_arms n [--records-only|--all-roots|--reductions] [file ...]
//        verify_arms n (--double|--marked) [--records-only] [file ...]
// The last two modes require both starts at 0 to be positive and nontrivial.
// In --marked mode the first arm must also start with the edge 0 -> n-1.
// These modes verify records only, without an ordinary rooted census.
// If no file is supplied read stdin. Mixed-n files are permitted. All records
// of the requested order must be valid; other orders are skipped and counted.
// Default rooted coverage is exhaustive at n=5,6. At n=7,8 the default checks
// the supplied records only. Use --all-roots only for an unpruned full census.
// For n=7,8 --reductions checks full coverage modulo the three sufficient
// reductions below. Their mathematical proofs and the smaller orders required
// by induction must be checked separately. No enumeration file is imported.
// The caller is responsible for a single bounded run under the project limits.
// A timeout, malformed record, missing record or uncovered case is never PASS.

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

namespace {
using U32 = std::uint32_t;
using U64 = std::uint64_t;
using Pairing = std::array<std::uint8_t,16>;
constexpr int max_n = 8, table_n = 6;
constexpr U32 ways[] = {1,1,3,15,105,945,10395,135135,2027025};
std::clock_t started;
std::string location;

[[noreturn]] void fail(const std::string& message) {
    throw std::runtime_error(location + ": " + message);
}
void budget() {
    // Leave headroom for shutdown and for the caller's hard CPU bound.
    const std::clock_t now = std::clock();
    if (now == std::clock_t(-1) || started == std::clock_t(-1))
        fail("CPU time unavailable");
    if (double(now - started)/CLOCKS_PER_SEC >= 24.5)
        fail("CPU limit approached; incomplete verification");
}

U32 edge(int i, int j) {
    if (i < j) std::swap(i,j);
    return U32(1) << (i*(i-1)/2+j);
}

// To remove u=2k-1 and v<u, first join their old mates if distinct,
// then move label u-1 into the gap at v. On a matching already pairing
// u with v this just removes that pair and compacts the labels.
inline Pairing remove_pair(Pairing p, int u, int v) {
    const int a = p[u], b = p[v];
    if (a != v) {
        p[a] = std::uint8_t(b);
        p[b] = std::uint8_t(a);
    }
    const int w = u-1;
    if (v != w) {
        const int c = p[w];
        p[v] = std::uint8_t(c);
        p[c] = std::uint8_t(v);
    }
    return p;
}

// Matching order: the first digit is the mate of the largest label,
// subsequent digits use the just-defined compaction. No sorting convention
// from a generator is assumed.
inline U32 rank_of(Pairing p, int k) {
    U32 index = 0;
    for (; k>1; --k) {
        const int u = 2*k-1;
        const int v = p[u];
        index += U32(v)*ways[k-1];
        p = remove_pair(p,u,v);
    }
    return index;
}
Pairing unrank(U32 index, int k) {
    if (!k) return Pairing{};
    const int u=2*k-1, v=int(index/ways[k-1]), w=u-1;
    auto p = unrank(index%ways[k-1],k-1);
    if (v!=w) {
        const int c=p[v];
        p[c]=std::uint8_t(w);
        p[w]=std::uint8_t(c);
    }
    p[u]=std::uint8_t(v);
    p[v]=std::uint8_t(u);
    return p;
}

struct Table {
    int words=0;
    std::vector<U64> entries;
    U64* row(U32 i) { return entries.data() + std::size_t(words)*i; }
    const U64* row(U32 i) const {
        return entries.data() + std::size_t(words)*i;
    }
};
class Universal {
    std::array<Table,table_n+1> table;
    U32 calls=0;

    // Row A, bit M means A union M consists of one alternating cycle.
    // For k>1, prescribing the exterior edge uv kills A if A also pairs
    // uv (a separate digon). Otherwise replacing A[u]-u-v-A[v] by one
    // edge preserves the number of cycles exactly. Generate the complete
    // table by concatenating its contracted blocks, using this recurrence.
    void build(int k) {
        auto& dst=table[k];
        dst.words=int((ways[k]+63)/64);
        dst.entries.assign(std::size_t(ways[k])*dst.words,0);
        if (k==1) {
            dst.entries[0]=1; // One coincident pair is a single digon.
            return;
        }
        const int u=2*k-1;
        const auto& src=table[k-1];
        for (U32 i=0;i<ways[k];++i) {
            if (!(i&1023)) budget();
            auto p=unrank(i,k);
            if (rank_of(p,k)!=i) fail("matching rank inverse failed");
            auto* out=dst.row(i);
            for (int v=0;v<u;++v) {
                if (p[u]==v) continue;
                U32 j=rank_of(remove_pair(p,u,v),k-1);
                const U64* in=src.row(j);
                const U32 offset=U32(v)*ways[k-1];
                const int shift=int(offset&63), at=int(offset>>6);
                for (int t=0;t<src.words;++t) {
                    out[at+t] |= in[t]<<shift;
                    if (shift && at+t+1<dst.words)
                        out[at+t+1] |= in[t]>>(64-shift);
                }
            }
        }
    }

    bool leaf(int k,const std::vector<Pairing>& rows,U32& witness) const {
        constexpr std::size_t capacity=(ways[table_n]+63)/64;
        std::array<U64,capacity> hit{};
        const auto& t=table[k];
        const int last=t.words-1;
        const U64 last_bits=~U64(0)>>(63-((ways[k]-1)&63));
        auto covered=[&]() {
            if ((hit[last]&last_bits)!=last_bits) return false;
            for (int w=0;w<last;++w)
                if (hit[w]!=~U64(0)) return false;
            return true;
        };
        U32 seen=0;
        for (const auto& p:rows) {
            const auto* add=t.row(rank_of(p,k));
            for (int w=0;w<=last;++w) hit[w]|=add[w];
            if (!(++seen&15) && covered()) return true;
            if (!(seen&16383)) budget();
        }
        for (int w=0;w<=last;++w) {
            const U64 missing=(~hit[w])&(w==last ? last_bits : ~U64(0));
            if (!missing) continue;
            unsigned b=0;
            while (!(missing&(U64(1)<<b))) ++b;
            witness=U32(64*w+b);
            return false;
        }
        return true;
    }

public:
    explicit Universal(int n) {
        for (int k=1;k<=std::min(n,table_n);++k) build(k);
    }

    bool check(int k,const std::vector<Pairing>& rows,U32& witness) {
        if (!(++calls&255)) budget();
        if (k<=table_n) return leaf(k,rows,witness);
        const int u=2*k-1;
        std::vector<Pairing> sub;
        sub.reserve(rows.size());
        for (int v=0;v<u;++v) {
            sub.clear();
            for (const auto& p:rows) {
                if (p[u]!=v) sub.push_back(remove_pair(p,u,v));
            }
            if (!check(k-1,sub,witness)) {
                witness+=U32(v)*ways[k-1];
                return false;
            }
        }
        return true;
    }
};

// Check the syntax and the actual paths, constructing the terminal matching
// solely from their last labels. L_i may use only smaller labels after i,
// R_i only larger ones. The path itself need not be monotone.
// Double and marked records replace L_0 by a second positive start.
enum class ArmMode { ordinary, doubled, marked };
Pairing read_row(const std::string& line,int n,U32 mask,ArmMode mode) {
    std::istringstream input(line);
    U32 once=0, twice=0, paired=0;
    int first[8];
    std::fill(first,first+n,-1);
    Pairing p{};
    std::string word;
    for (int start=0;start<2*n;++start) {
        if (!(input>>word) || word.empty() || word.size()>std::size_t(n))
            fail("missing arm or invalid arm length at start "+std::to_string(start));
        const int origin=start/2;
        if (word.front()!=char('0'+origin)) fail("wrong starting label: "+word);
        const bool at_double=origin==0 && mode!=ArmMode::ordinary;
        if (at_double && word.size()<2) fail("trivial doubled arm at 0");
        if (start==0 && mode==ArmMode::marked && word[1]!=char('0'+n-1))
            fail("first arm at 0 must take edge to n-1");
        const bool positive=at_double || (start&1);
        U32 used=0;
        int previous=-1;
        for (char c:word) {
            const int v=c-'0';
            if (v<0 || v>=n) fail("label out of range: "+word);
            const U32 bit=U32(1)<<v;
            if (used&bit) fail("repeated vertex: "+word);
            used|=bit;
            if (previous>=0) {
                if (positive ? v<=origin : v>=origin)
                    fail("arm on wrong side of start: "+word);
                const U32 e=edge(previous,v);
                if (!(mask&e)) fail("nonedge: "+word);
                if (twice&e) fail("edge used more than twice: "+word);
                twice|=once&e;
                once|=e;
            }
            previous=v;
        }
        const U32 at=U32(1)<<previous;
        if (paired&at) fail("more than two terminals at a label");
        if (first[previous]<0) first[previous]=start;
        else {
            const int mate=first[previous];
            p[start]=std::uint8_t(mate);
            p[mate]=std::uint8_t(start);
            paired|=at;
        }
    }
    if (input>>word) fail("extra fields after the 2n arms");
    if (twice!=mask || once!=mask) fail("not every graph edge occurs twice");
    if (paired!=(U32(1)<<n)-1) fail("labels without exactly two terminal arms");
    return p;
}

// Bit i denotes the vertex i, and x=0. All neighborhoods in a prefix or
// complement are taken in the induced subgraph. These are sufficient
// *acceptance* tests, so a failed test simply leaves more records to check.
struct ReductionGraph {
    int n;
    U32 all;
    std::array<U32,8> adj{};
    static U32 bit(int v) { return U32(1)<<v; }
    static bool singleton(U32 s) { return s && !(s&(s-1)); }
    static int size(U32 s) {
        int count=0;
        for (;s;s&=s-1) ++count;
        return count;
    }
    ReductionGraph(int order,U32 mask):n(order),all(bit(n)-1) {
        for (int i=1;i<n;++i) for (int j=0;j<i;++j)
            if (mask&edge(i,j)) {
                adj[i]|=bit(j);
                adj[j]|=bit(i);
            }
    }
    bool connected(U32 s) const {
        if (!s) return false;
        U32 reached=s&(-s);
        for (;;) {
            if (reached==s) return true;
            const U32 old=reached;
            for (int v=0;v<n;++v)
                if (reached&bit(v)) reached|=adj[v]&s;
            if (reached==old) return false;
        }
    }
    bool tree(U32 s) const {
        int degrees=0;
        for (int i=0;i<n;++i)
            if (s&bit(i)) degrees+=size(adj[i]&s);
        return degrees==2*(size(s)-1) && connected(s);
    }
    bool complete(U32 s) const {
        for (int i=0;i<n;++i)
            if ((s&bit(i)) && (adj[i]&s)!=(s^bit(i))) return false;
        return true;
    }
    bool good(U32 s,int r) const {
        if (!(s&bit(r))) return false;
        const U32 rest=s^bit(r);
        return (adj[r]&rest)!=rest && connected(s) && connected(rest);
    }
    bool rule1() const {
        for (int y=1;y<n;++y) if (adj[0]&bit(y)) {
            const U32 K=all^(1|bit(y)), A=adj[0]&K, B=adj[y]&K;
            if (!(B&~A) || !connected(K) || complete(K)) continue;
            if (!(A&B)) return true;
            for (int r=1;r<n;++r)
                if (((A^B)&bit(r)) && good(K,r)) return true;
        }
        return false;
    }
    bool rule2() const {
        for (int a=2;a<n;++a) for (int b=1;b<a;++b) {
            if (!(adj[a]&bit(b))) continue;
            const U32 K=all^(bit(a)|bit(b)), A=adj[a]&K, B=adj[b]&K;
            if (A==B) continue;
            const U32 C=A&B;
            if (C!=0 && C!=1 && !(singleton(C) && (A&~B) && (B&~A)))
                continue;
            if (good(K,0)) return true;
        }
        return false;
    }
    bool rule3() const {
        for (U32 K=1;K<all;K+=2) {
            const U32 R=all^K;
            const int k=size(K), t=n-k;
            if (k<3 || t<2) continue;
            if (k<5 ? !(singleton(adj[0]&K) && tree(K)) : !good(K,0))
                continue;
            if (t<4 ? !tree(R) : !connected(R)) continue;
            U32 C=0, eligible=0, leaves=0;
            for (int h=0;h<n;++h) if (K&bit(h)) {
                const U32 contacts=adj[h]&R;
                if (!contacts) continue;
                C|=bit(h);
                if (t<4 ? singleton(contacts) : contacts!=R) eligible|=bit(h);
                if (singleton(adj[h]&K)) leaves|=bit(h);
            }
            if (C&~U32(1)) C&=~U32(1);
            if (!C) continue;
            if (!(C&~eligible)) return true;
            if (k<5 && (C&eligible&leaves&~U32(1))) return true;
        }
        return false;
    }
    int reduction() const {
        if (rule1()) return 1;
        if (rule2()) return 2;
        if (rule3()) return 3;
        return 0;
    }
};

// Every root-preserving relabeling is allowed; do not identify two choices
// merely by an invariant. Maintain one bit per labeled graph up to 2^28.
// A byte table for each permutation makes marking each orbit inexpensive.
class Coverage {
    int n;
    U32 limit;
    std::vector<U64> done;
    using Translate=std::array<std::array<U32,256>,4>;
    std::vector<Translate> transforms;

    bool marked(U32 m) const { return (done[m>>6]>>(m&63))&1; }

    bool eligible(U32 m) const {
        // Root 0 is neither universal nor a cut, and G is connected:
        // equivalently, its degree is in [1,n-2] and G-0 is connected.
        U32 root=0, edges[8]={};
        for (int i=1;i<n;++i) {
            if (m&edge(i,0)) ++root;
            for (int j=1;j<i;++j) if (m&edge(i,j)) {
                edges[i]|=U32(1)<<j;
                edges[j]|=U32(1)<<i;
            }
        }
        if (root==0 || root==U32(n-1)) return false;
        U32 visited=2;
        for (;;) {
            U32 old=visited;
            for (int v=1;v<n;++v)
                if (visited&(U32(1)<<v)) visited|=edges[v];
            if (old==visited) break;
        }
        return visited==(U32(1)<<n)-2;
    }
    // Delete vertex 0. First enumerate every graph H on q=n-1 vertices up
    // to actual permutations, collecting the stabilizer of the chosen H.
    // For connected H the admissible roots have arbitrary nonempty proper
    // neighborhoods, and two give isomorphic rooted graphs exactly when
    // their neighborhoods are in the same stabilizer orbit.
    void large_census(bool reductions) const {
        const int q=n-1;
        const U32 end=U32(1)<<(q*(q-1)/2);
        std::vector<std::uint8_t> seen(end);
        using Permutation=std::array<int,8>;
        std::vector<Permutation> stabilizer;
        U32 connected_bases=0, rooted=0, missing=0, first_missing=0;
        U32 hits[4]={};
        for (U32 h=0;h<end;++h) {
            if (!(h&65535)) budget();
            if (seen[h]) continue;
            budget();
            U32 base=0;
            int a[21], b[21], count=0;
            for (int i=1;i<q;++i) for (int j=0;j<i;++j)
                if (h&edge(i,j)) {
                    base|=edge(i+1,j+1);
                    a[count]=i;
                    b[count]=j;
                    ++count;
                }
            stabilizer.clear();
            Permutation pi{};
            std::iota(pi.begin(),pi.end(),0);
            do {
                U32 mapped=0;
                for (int i=0;i<count;++i) mapped|=edge(pi[a[i]],pi[b[i]]);
                seen[mapped]=1;
                if (mapped==h) stabilizer.push_back(pi);
            } while (std::next_permutation(pi.begin(),pi.begin()+q));
            if (!seen[h] || stabilizer.empty()) fail("identity permutation missing");
            const ReductionGraph H(n,base);
            if (!H.connected(H.all^1)) continue;
            ++connected_bases;
            std::array<bool,128> visited{};
            for (U32 s=1;s+1<(U32(1)<<q);++s) {
                if (visited[s]) continue;
                for (const auto& aut:stabilizer) {
                    U32 target=0;
                    for (int i=0;i<q;++i)
                        if (s&(U32(1)<<i)) target|=U32(1)<<aut[i];
                    visited[target]=true;
                }
                U32 m=base;
                for (int i=0;i<q;++i) if (s&(U32(1)<<i)) m|=edge(i+1,0);
                if (!eligible(m)) fail("ineligible graph generated");
                ++rooted;
                const int rule=reductions ? ReductionGraph(n,m).reduction() : 0;
                ++hits[rule];
                if (rule==0 && !marked(m)) {
                    if (!missing) first_missing=m;
                    ++missing;
                }
            }
        }
        std::cout<<"n="<<n<<" connected_bases="<<connected_bases
                 <<" rooted_classes="<<rooted<<" rule1="<<hits[1]
                 <<" rule2="<<hits[2]<<" rule3="<<hits[3]
                 <<" residual="<<hits[0]<<" missing="<<missing<<"\n";
        if (missing)
            fail("no certified rooted isomorph for n="+std::to_string(n)+
                 " m="+std::to_string(first_missing));
    }
public:
    Coverage(int size,bool enabled):n(size),limit(U32(1)<<(n*(n-1)/2)) {
        if (!enabled) return;
        done.resize((limit+63)/64);
        std::array<int,8> pi{};
        std::iota(pi.begin(),pi.end(),0);
        std::size_t count=1;
        for (int i=2;i<n;++i) count*=i;
        transforms.reserve(count);
        do {
            transforms.emplace_back();
            auto& trans=transforms.back();
            U32 dest[32]={};
            for (int i=1;i<n;++i)
                for (int j=0;j<i;++j)
                    dest[i*(i-1)/2+j]=edge(pi[i],pi[j]);
            for (int b=0;b<4;++b) {
                trans[b][0]=0;
                for (int j=0;j<8;++j)
                    for (int k=0;k<(1<<j);++k)
                        trans[b][(1<<j)+k]=trans[b][k]|dest[8*b+j];
            }
        } while (std::next_permutation(pi.begin()+1,pi.begin()+n));
        if (transforms.size()!=count) fail("incorrect permutation count");
    }
    void certify(U32 m) {
        if (done.empty() || marked(m)) return;
        for (const auto& t:transforms) {
            U32 z=t[0][m&255] | t[1][(m>>8)&255] |
                  t[2][(m>>16)&255] | t[3][m>>24];
            done[z>>6]|=U64(1)<<(z&63);
        }
    }
    void finish(bool reductions) const {
        if (done.empty()) return;
        location="rooted graph coverage";
        if (n>=7) {
            large_census(reductions);
            return;
        }
        for (U32 m=0;m<limit;++m) {
            if (!(m&65535)) budget();
            if (marked(m)) continue;
            if (eligible(m))
                fail("no certified rooted isomorph for n="+std::to_string(n)+
                     " m="+std::to_string(m));
        }
    }
};

U64 number(const std::string& field,U64 maximum) {
    if (field.empty()) fail("empty integer");
    U64 value=0;
    for (char c:field) {
        if (c<'0' || c>'9') fail("expected nonnegative decimal integer");
        U64 d=U64(c-'0');
        if (d>maximum || value>(maximum-d)/10) fail("integer out of bounds");
        value=10*value+d;
    }
    return value;
}

class Verifier {
    int wanted;
    bool full, reductions;
    ArmMode mode;
    Universal universal;
    Coverage coverage;
    std::vector<U32> stamp;
    U32 records=0;
    U64 rows=0, skipped=0;
public:
    Verifier(int n,bool exhaustive,bool reduced,ArmMode kind):
        wanted(n),full(exhaustive),reductions(reduced),mode(kind),
        universal(n),coverage(n,exhaustive),stamp(ways[n]) {}

    void read(std::istream& in,const std::string& name) {
        std::string line;
        U64 lineno=0;
        while (std::getline(in,line)) {
            ++lineno;
            location=name+":"+std::to_string(lineno);
            budget();
            std::istringstream h(line);
            std::string a,b,c,junk;
            if (!(h>>a)) continue;
            if (!(h>>b>>c) || (h>>junk)) fail("expected header n m r");
            const int n=int(number(a,max_n));
            if (n<5) fail("record order must be 5 through 8");
            const U32 m=U32(number(b,(U32(1)<<(n*(n-1)/2))-1));
            const U64 r=number(c,0xffffffffULL);
            if (!r) fail("empty certificate");
            const auto header=location;
            std::vector<Pairing> matchings;
            if (n==wanted) {
                if (++records==0) fail("too many records");
                matchings.reserve(std::size_t(std::min<U64>(r,ways[n])));
            } else ++skipped;

            for (U64 z=0;z<r;++z) {
                if (!(z&1023)) budget();
                if (!std::getline(in,line)) fail("truncated certificate");
                ++lineno;
                if (n!=wanted) continue;
                location=name+":"+std::to_string(lineno);
                Pairing p=read_row(line,n,m,mode);
                ++rows;
                const U32 id=rank_of(p,n);
                if (id>=ways[n]) fail("terminal matching index out of range");
                if (stamp[id]!=records) {
                    stamp[id]=records;
                    matchings.push_back(p);
                }
            }
            if (n!=wanted) continue;
            location=header+" (n="+a+" m="+b+")";
            U32 bad=0;
            if (!universal.check(n,matchings,bad)) {
                const auto p=unrank(bad,n);
                std::ostringstream s;
                s<<"exterior matching not answered (zero-based arm indices)";
                for (int i=0;i<2*n;++i)
                    if (i<p[i]) s<<" "<<i<<"-"<<int(p[i]);
                fail(s.str());
            }
            coverage.certify(m);
        }
        if (in.bad() || !in.eof()) fail("input error");
    }
    void finish() const {
        if (!records) fail("no records of the requested order");
        coverage.finish(reductions);
        budget();
        std::cout<<"PASS n="<<wanted<<" records="<<records<<" rows="<<rows
                 <<" skipped_other_orders="<<skipped
                 <<" arms="<<(mode==ArmMode::marked ? "marked" :
                              mode==ArmMode::doubled ? "double" : "ordinary")
                 <<" rooted_coverage="<<(reductions ? "exhaustive_with_reductions" :
                                          full ? "exhaustive" : "NOT_CHECKED")
                 <<" cpu_s="<<double(std::clock()-started)/CLOCKS_PER_SEC<<"\n";
    }
};
} // namespace

int main(int argc,char** argv) {
    started=std::clock();
    location="arguments";
    try {
        if (argc<2) fail("usage: verify_arms n [--records-only|--all-roots|--reductions|--double|--marked] [file ...]");
        int n=int(number(argv[1],max_n));
        if (n<5) fail("requested n must be 5 through 8");
        bool full=n<=6, reductions=false;
        bool coverage_set=false;
        ArmMode mode=ArmMode::ordinary;
        int next=2;
        while (next<argc) {
            std::string option=argv[next];
            if (option.compare(0,2,"--")!=0) break;
            ++next;
            if (option=="--") break;
            if (option=="--marked") mode=ArmMode::marked;
            else if (option=="--double") {
                if (mode==ArmMode::ordinary) mode=ArmMode::doubled;
            } else {
                if (coverage_set) fail("multiple coverage options");
                coverage_set=true;
                if (option=="--records-only") full=false;
                else if (option=="--all-roots") full=true;
                else if (option=="--reductions") {
                    if (n<7) fail("--reductions applies only at n=7,8");
                    full=true;
                    reductions=true;
                } else fail("unknown option: "+option);
            }
        }
        if (mode!=ArmMode::ordinary) {
            if (coverage_set && full) fail("ordinary rooted census requires ordinary arms");
            full=false;
        }
        location="setup";
        Verifier verifier(n,full,reductions,mode);
        if (next==argc) verifier.read(std::cin,"stdin");
        else for (;next<argc;++next) {
            location=argv[next];
            std::ifstream input(argv[next]);
            if (!input) fail("cannot open file");
            verifier.read(input,argv[next]);
        }
        verifier.finish();
        return 0;
    } catch (const std::exception& e) {
        std::cerr<<"FAIL "<<e.what()<<"\n";
        return 1;
    }
}

