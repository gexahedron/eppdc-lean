"""Checks 2 and 3: the case distinction for all connected graphs with 5..8 vertices and every eligible vertex.
Every rooted graph (G,x) is given as H=G-x (connected, from the atlas) and a nonempty proper subset N(x).
The procedure follows the text; every structural fact used by a case is an assertion.  With build=True the
explicit order is assembled (inductive orders are found by exhaustive search among orders with the prescribed
first vertex) and tested with armfam or, for ordinary seven-vertex orders, ../09_cuts_b/flexd.
usage: cases.py N         (structure, order N; N=9 stands for random graphs of orders 9..14)
       cases.py N build [sample]"""
import sys, os, itertools, random, subprocess
from collections import Counter
from functools import lru_cache
import networkx as nx
here=os.path.dirname(os.path.abspath(__file__))
BUILD='build' in sys.argv
STAT=Counter()
class Done(Exception): pass
def sub(G,S): return G.subgraph(S)
def conn(G,S): S=set(S); return len(S)>0 and nx.is_connected(G.subgraph(S))
def comps(G,S): return [set(c) for c in nx.connected_components(G.subgraph(S))]
def complete(G,S): k=len(S); return G.subgraph(S).number_of_edges()==k*(k-1)//2
def tree(G,S): return conn(G,S) and G.subgraph(S).number_of_edges()==len(S)-1
def eligible(G,S,x): S=set(S); return x in S and conn(G,S) and conn(G,S-{x}) and any(w!=x and not G.has_edge(x,w) for w in S)
def fam(order,E,extra=''):
    r={v:i for i,v in enumerate(order)}
    e=' '.join('%d%d'%(r[a],r[b]) for a,b in E)
    return cached(len(order),e,extra or ' '.join('%d- %d+'%(i,i) for i in range(len(order))))
@lru_cache(None)
def cached(n,e,s):
    if n == 7 and s == " ".join("%d- %d+" % (i, i) for i in range(n)):
        ans = subprocess.run([here+"/../09_cuts_b/flexd"], input="F 7 "+e+"\n",
                             capture_output=True, check=True, text=True).stdout.strip()
        if ans not in ("1", "0"):
            raise RuntimeError(("Undecided order", e, ans))
        return ans == "1"
    return subprocess.run([here+"/armfam", str(n), e, s], capture_output=True,
                          text=True, check=True).stdout.split()[2] == "1"
def flexible(G,order): return fam(order,sorted_edges(G,order))
def sorted_edges(G,order):
    r={v:i for i,v in enumerate(order)}
    return sorted(G.subgraph(order).edges(),key=lambda e:sorted((r[e[0]],r[e[1]])))
def IH(G,S,first=None,last=None):
    """appeal to induction: verified hypotheses; returns an order with the prescribed extreme vertex"""
    S=set(S); n=G.number_of_nodes(); assert 5<=len(S)<n,('size',len(S),n)
    x=first if first is not None else last
    if x is None:
        c=[v for v in S if eligible(G,S,v)]; assert c; x=c[0]
    assert eligible(G,S,x),'not eligible'
    rest=sorted(S-{x})
    if not BUILD: o=[x]+rest
    else:
        for p in itertools.permutations(rest):
            o=[x]+list(p)
            if flexible(G,o): break
        else: raise AssertionError('no flexible order')
    return o[::-1] if last is not None else o
def treeorder(G,S,first=None,last=None):
    S=set(S); assert tree(G,S) and 3<=len(S)<=4
    T=G.subgraph(S); lv=[v for v in S if T.degree(v)==1]
    if first is None: first=[v for v in lv if v!=last][0]
    if last is None: last=[v for v in lv if v!=first][0]
    assert first in lv and last in lv and first!=last
    if len(lv)==2: return nx.shortest_path(T,first,last)
    c=[v for v in S if T.degree(v)==3][0]; r=[v for v in lv if v not in(first,last)][0]
    return [first,c,r,last]
def anyorder(G,S,first=None,last=None):
    return IH(G,S,first,last) if len(set(S))>=5 else treeorder(G,S,first,last)
def pair(G,D,a,b):
    """lem:pair for a<b after the order D"""
    assert G.has_edge(a,b)
    con=[v for v in D if G.has_edge(v,a) or G.has_edge(v,b)]
    A=[v for v in con if not G.has_edge(v,b)]; Bx=[v for v in con if not G.has_edge(v,a)]
    com=[v for v in con if G.has_edge(v,a) and G.has_edge(v,b)]
    if A and con[-1] not in com: STAT['pair(i)']+=1
    else:
        assert A and Bx and con[-1] in com and con[-2] in Bx,'pair'; STAT['pair(ii)']+=1
    return D+[a,b]
def greatest(G,D,R,hR):
    h=[v for v in D if any(G.has_edge(v,r) for r in R)][-1]
    assert hR[0]==h and set(hR[1:])==set(R); return D+hR[1:]
def strong(G,v,Y,last):
    """order of Y making a strong double system on v,Y ending at last"""
    if not BUILD: return sorted(set(Y)-{last})+[last]
    k=len(Y); ex='0+! 0+! '+' '.join('%d- %d+'%(i,i) for i in range(1,k+1))
    for p in itertools.permutations(sorted(set(Y)-{last})):
        o=[v]+list(p)+[last]
        if fam(o,sorted_edges(G,o),ex): return o[1:]
    raise AssertionError('no strong double')
def four(G,x,v,D):
    """lem ind:four"""
    n=G.number_of_nodes(); C={d for d in D if G.has_edge(v,d)}; assert len(C)>=2 and n>=6
    if C==D:
        for l in D:
            try: return ('full',strong(G,v,D,l))
            except AssertionError: pass
        raise AssertionError
    if any(all(G.has_edge(u,w) for w in (D|{v})-{u}) for u in D):
        return ('fullsingle',IH(G,D|{v},first=v)[1:])
    deg=sorted(G.subgraph(D).degree(d) for d in D)
    if deg==[2,2,2,2]:
        p,q=[(p,q) for p in D for q in D if G.has_edge(p,q) and p in C and q not in C][0]
        r=[r for r in D-{p,q} if G.has_edge(r,q)][0]; s=(D-{p,q,r}).pop(); assert G.has_edge(r,s) and G.has_edge(s,p)
        rem=(r,s); keep={p,q}
    elif deg==[2,2,3,3]:
        lo=[d for d in D if G.subgraph(D).degree(d)==2]; hi=list(D-set(lo)); assert C==set(lo)
        keep={hi[0],lo[0]}; rem=(hi[1],lo[1])
    else:
        assert deg==[1,2,2,3]
        a=[d for d in D if G.subgraph(D).degree(d)==3][0]; d=[d for d in D if G.subgraph(D).degree(d)==1][0]
        assert a not in C; keep=D-{a,d}; assert keep&C; rem=(a,d)
        if n==6 and keep<=C: return ('paw',(a,d,sorted(keep)))
    R=set(G)-set(rem)
    if n>=7: o=IH(G,R,first=x)
    else:
        assert len(R)==4 and tree(G,R); o=treeorder(G,R,first=x); assert G.degree(o[1])and len([v for v in R if G.subgraph(R).degree(v)==1])==2
    for a,b in (rem,rem[::-1]):
        try: return ('done',pair(G,o,a,b))
        except AssertionError as e:
            if str(e)!='pair': raise
    raise AssertionError('pair fails both ways')
def bridgecase(G,x,u,v,Dn,Bn):
    """uv bridge, u in Dn, v in Bn, x in Bn"""
    assert x!=v and len(Dn)>=2 and len(Bn)>=2
    tD=len(Dn)==3 and complete(G,Dn); tB=len(Bn)==3 and complete(G,Bn)
    if tD and tB: return 'barbell',None
    n=G.number_of_nodes()
    A=nx.Graph(G.subgraph(Bn)); w=100; A.add_edge(v,w)
    Z=nx.Graph(G.subgraph(Dn)); z=100; Z.add_edge(u,z)
    def side(Q,k,first,tri,c,leaf):
        assert len(Q)<n
        if tri:
            a,b=[t for t in Q if t not in(c,leaf)]
            if first==leaf: return [leaf,c,a,b]
            return [first,b if first==a else a,c,leaf]
        if len(Q)>=5:
            H=nx.Graph(Q); H.add_nodes_from(range(200,200+n-len(Q))) # to pass the size test only
            return IH(H,set(Q),first=first)
        return treeorder(Q,set(Q),first=first)
    oB=side(A,len(Bn),x,tB,v,w); oD=side(Z,len(Dn),z,tD,u,z)
    i=oB.index(w); mid=oD[1:] if oB.index(v)<i else oD[1:][::-1]
    return 'bridge',oB[:i]+mid+oB[i+1:]
def leaf(G,x):
    v=next(iter(G[x])); J=set(G)-{x,v}; n=G.number_of_nodes()
    if conn(G,J):
        k=len(J)
        if tree(G,J) or (k>=5 and not complete(G,J)):
            o=IH(G,J) if k>=5 else treeorder(G,J); return 'leaf: J flexible',pair(G,o,v,x)[::-1]
        C={j for j in J if G.has_edge(v,j)}; assert len(C)>=2
        if complete(G,J): assert k>=3; return 'leaf: J clique',[x,v]+strong(G,v,J,sorted(C)[0])
        assert k==4 and n==6
        t,o=four(G,x,v,J)
        if t in('full','fullsingle'): return 'leaf: J four '+t,[x,v]+o
        if t=='done': return 'leaf: J four done',o
        a,d,(b,c)=o; return 'leaf: paw',[x,v,b,c,a,d]
    units=[('s',1,[x],True)]
    for C in comps(G,J):
        k=len(C); con={c for c in C if G.has_edge(v,c)}
        if k==1: units.append(('s',1,list(C))); continue
        assert len(con)>=2
        if k==2: units.append(('bare',2,sorted(C)))
        elif complete(G,C): units.append(('full',2,strong(G,v,C,sorted(con)[0])))
        elif tree(G,C) or k>=5: units.append(('s',1,IH(G,C) if k>=5 else treeorder(G,C)))
        else:
            assert n>=7; t,o=four(G,x,v,C)
            if t=='done': return 'leaf: comp pair removal',o
            assert t!='paw'; units.append(('full',2,o) if t=='full' else ('s',1,o))
    X,U=units[0],units[1:]; assert len(U)>=2
    S=[u for u in U if u[1]==1]; D=[u for u in U if u[1]==2]; N=1+len(S)+2*len(D)
    if N>=6:
        L=[X,D[0]] if D else [X,S[0],S[1]]; R=[u for u in U if not any(u is w for w in L)]
        assert sum(u[1] for u in L)==3 and sum(u[1] for u in R)>=3; lab='N>=6'
    elif N==3: L=[X];R=S; assert len(S)==2 and not D; lab='N=3'
    elif N==4: L=[X,S[0]]; R=S[1:]+D; assert sum(u[1] for u in R)==2; lab='N=4'
    elif S: L=[X,S[0]]; R=S[1:]+D; assert N==5 and sum(u[1] for u in R)==3 and R[0][1]==1; lab='N=5 single'
    else:
        assert len(D)==2; D.sort(key=lambda u:u[0]!='full'); assert D[0][0]=='full' or D[1][0]=='bare'
        L=[X,D[0]];R=[D[1]]; lab='N=5 doubles'
    o=[]
    for i,u in enumerate(L): o+=u[2][::-1]
    o+=[v]
    for u in R: o+=u[2]
    return 'leaf: star '+lab,o
def twoconn(G,x):
    n=G.number_of_nodes(); assert n>=7
    H=set(G)-{x}; Y=set(G[x]); Z=H-Y; assert len(Y)>=2 and Z and len(H)>=6
    HG=G.subgraph(H)
    if nx.is_biconnected(HG):
        U={z for z in Z if any(y in Y for y in G[z])}; W=Z-U; assert U
        univ={h for h in H if HG.degree(h)==len(H)-1}
        good=[(y,z) for y in Y for z in U if G.has_edge(y,z) and conn(G,H-{y,z})]
        assert good,'no nonseparating edge'
        if not U<=univ:
            c=[(y,z) for y,z in good if z not in univ]; assert c; y,z=c[0]
            R=H-{y,z}; assert len(R)>=4
            return '2c: nonseparating edge',greatest(G,[x,y,z],R,IH(G,R|{z},first=z))
        for z in Y:
            nn=[h for h in H if h!=z and not G.has_edge(z,h)]; ay=[a for a in nn if a in Y]
            if ay and len(nn)>=2:
                a=ay[0]; return '2c: universal, second non-neighbour',pair(G,IH(G,H-{a},last=z),a,x)[::-1]
        if not W:
            nonE=[e for e in itertools.combinations(sorted(H),2) if not G.has_edge(*e)]
            assert all(set(e)<=Y for e in nonE) and len({t for e in nonE for t in e})==2*len(nonE) and Y<H and n-1>=6
            return '2c: clique minus matching',None
        assert complete(G,Y) and len(U)>=2 and not any(G.has_edge(y,w) for y in Y for w in W)
        y,u=min(Y),min(U)
        if n>=8:
            w=min(W); R=H-{y,u,w}; assert len(R)>=4
            return '2c: layers n>=8',greatest(G,[x,y,u,w],R,IH(G,R|{w},first=w))
        k=(len(Y),len(U),len(W)); y2,u2=max(Y),max(U)
        if k==(2,3,1):
            w=min(W); u1=[t for t in U if t not in(u,u2)][0]; o=[x,y,u,u1,w]
            assert set(G[x])&set(o)=={y} and all(G.has_edge(*e) or set(e)=={y,w} for e in itertools.combinations(o[1:],2))
        elif k==(3,2,1):
            w=min(W); y1=[t for t in Y if t not in(y,y2)][0]; o=[x,y1,y,u,w]
            assert set(G[w])&set(o)=={u} and all(G.has_edge(*e) or set(e)=={x,u} for e in itertools.combinations(o[:4],2))
        else:
            assert k==(2,2,2); w,w2=sorted(W); o=[x,y,u,w2,w]
            assert set(tuple(sorted(e)) for e in G.subgraph(o).edges())-{(w,w2)}=={tuple(sorted(e)) for e in((x,y),(y,u),(u,w),(u,w2))}
        return '2c: seven %s%s'%(k,'' if k!=(2,2,2) else ' edge' if G.has_edge(w,w2) else ' indep'),greatest(G,o,{y2,u2},[w,u2,y2])
    cuts=set(nx.articulation_points(HG)); bl=[set(b) for b in nx.biconnected_components(HG)]
    for c in cuts: assert all(C&Y for C in comps(G,H-{c}))
    ends=[b for b in bl if len(b&cuts)==1]; assert len(ends)>=2
    c1=[y for y in Y-cuts if any(z in Z for z in G[y])]
    if c1:
        y=c1[0]; B=[b for b in ends if y not in b][0]; z=min((B-cuts)&Y)
        assert not G.has_edge(y,z) and conn(G,H-{y,z})
        if any(h not in(z,y) and not G.has_edge(z,h) for h in H):
            return '2c: cut, noncut boundary',pair(G,IH(G,H-{y},last=z),y,x)[::-1]
        c=(B&cuts).pop(); assert H==B|{y} and set(G[y])-{x}=={c} and c in Z
        yp=[p for p in B&Y if any(q in B&Z for q in G[p])][0]; assert yp!=c and yp not in cuts
        return '2c: cut, pendant',pair(G,IH(G,H-{yp},last=y),yp,x)[::-1]
    W=comps(G,Z)[0]; C={y for y in Y if any(w in W for w in G[y])}; assert len(C)>=2
    D={y:[d for d in comps(G,H-{y}) if W<=d][0] for y in C}; K_={y:H-D[y] for y in C}
    for y in C: assert conn(G,K_[y]) and len(K_[y])>=2 and C-{y}<=D[y]
    for y,t in itertools.combinations(C,2): assert not K_[y]&K_[t]
    tri=lambda y:len(K_[y])==3 and complete(G,K_[y])
    m=min(len(K_[y]) for y in C); assert 2*m<=n-2 and n-1-m>=4
    for y in sorted(C):
        if len(D[y])>=4 and not tri(y):
            o=IH(G,D[y]|{x},first=x); h=[q for q in o if any(k in G[q] for k in K_[y])][-1]
            assert h!=x and set(G[h])&K_[y]=={y}
            return '2c: cut, K_y',greatest(G,o,K_[y],anyorder(G,K_[y]|{h},first=h))
    assert all(tri(y) for y in C) and n>=8 and all(K_[y]<=Y for y in C)
    if n>=9:
        y,t=sorted(C)[:2]; z=min(K_[t]-{t}); a,b=sorted(K_[y]-{y}); assert len(D[y])>=5
        assert len(set(G[z])&D[y])==2
        o=IH(G,D[y],last=z); con=[q for q in o if G.has_edge(q,y) or G.has_edge(q,x)]
        assert complete(G,{y,a,b,x}) and con[-1]==z and not G.has_edge(z,y) and any(G.has_edge(q,y) and not G.has_edge(q,x) for q in o)
        assert not any(G.has_edge(q,s) for q in o for s in(a,b))
        return '2c: last triangle',(o+[y,a,b,x])[::-1]
    y,t=sorted(C); assert len(C)==2 and len(W)==1 and H==K_[y]|K_[t]|W
    return '2c: eight vertices',None
def solve(G,x):
    n=G.number_of_nodes(); assert eligible(G,set(G),x) and n>=5
    br=[]
    for u,v in nx.bridges(G):
        Q=nx.Graph(G); Q.remove_edge(u,v); a=set(nx.node_connected_component(Q,u)); b=set(G)-a
        if len(a)>=2 and len(b)>=2: br.append((u,v,a,b))
    if br:
        u,v,a,b=br[0]
        if x in a: u,v,a,b=v,u,b,a
        return bridgecase(G,x,u,v,a,b)
    if G.degree(x)==1: return leaf(G,x)
    if nx.is_biconnected(G): return twoconn(G,x) if n>=7 else ('small 2-connected (s:finite)',None)
    l=set()
    for v in nx.articulation_points(G):
        assert v!=x; Y=[c for c in comps(G,set(G)-{v}) if x in c][0]; J=Y-{x}; assert J and set(G)-Y-{v}
        for c in comps(G,set(G)-{v}): assert len(c)==1 or sum(G.has_edge(v,q) for q in c)>=2
        cj=conn(G,J)
        l.add('s:cuts' if not cj and n>=7 else 's:connectedcut' if cj and len(J)>=4 else 's:smallcut')
        if 's:smallcut' in l: assert 2<=len(Y) and (len(Y)<=4 or l!={'s:smallcut'})
    return 'cut vertex: '+'/'.join(sorted(l)),None
def rooted(n):
    for H in nx.graph_atlas_g():
        if H.number_of_nodes()==n-1 and nx.is_connected(H):
            for k in range(1,n-1):
                for N in itertools.combinations(range(n-1),k):
                    G=nx.Graph(H); G.add_edges_from((n-1,i) for i in N); yield G,n-1
def main():
    n=int(sys.argv[1]); cnt=Counter(); tested=Counter(); bad=0
    L=rooted(n)
    if n==9:   # random graphs whose deletion H is a tree-like union of triangles, edges and small blocks
        def rnd():
            random.seed(5)
            for _ in range(2000):   # triangles y_i a_i b_i attached at y_i to a connected set missed by x
                k=random.randint(2,3); w=random.randint(2 if k==2 else 1,4); Q=nx.Graph(); Q.add_node(0)
                for i in range(1,w): Q.add_edge(i,random.randrange(i))
                for i,j in itertools.combinations(range(w),2):
                    if random.random()<.3: Q.add_edge(i,j)
                ys=[w+3*i for i in range(k)]
                for y in ys:
                    Q.add_edges_from([(y,y+1),(y,y+2),(y+1,y+2)]); Q.add_edges_from((y,i) for i in random.sample(range(w),random.randint(1,w)))
                for y,t in itertools.combinations(ys,2):
                    if random.random()<.4: Q.add_edge(y,t)
                N=w+3*k+1; G=nx.Graph(Q); G.add_edges_from((N-1,i) for i in range(w,N-1)); yield G,N-1
            for _ in range(6000):
                N=random.randint(9,13); Q=nx.Graph(); Q.add_node(0)
                while Q.number_of_nodes()<N-1:
                    r=random.choice(list(Q)); k=Q.number_of_nodes(); s=min(random.choice([1,2,2,2,3]),N-1-k)
                    if s==1: Q.add_edge(r,k)
                    elif s==2: Q.add_edges_from([(r,k),(r,k+1),(k,k+1)])
                    else: Q.add_edges_from([(r,k),(k,k+1),(k+1,k+2),(k+2,r)])
                cut=set(nx.articulation_points(Q)); nb=set(Q)-cut|{c for c in cut if random.random()<.7}
                if len(nb)==N-1: nb.discard(random.choice(sorted(cut)) if cut else 0)
                G=nx.Graph(Q); G.add_edges_from((N-1,i) for i in nb)
                if eligible(G,set(G),N-1): yield G,N-1
        L=rnd()
    if BUILD:
        L=list(L); uniq=[]; b={}
        for G,x in L:
            nx.set_node_attributes(G,{v:int(v==x) for v in G},'r'); h=nx.weisfeiler_lehman_graph_hash(G,node_attr='r')
            if any(nx.is_isomorphic(G,Q,node_match=lambda p,q:p==q) for Q in b.get(h,[])): continue
            b.setdefault(h,[]).append(G); uniq.append((G,x))
        L=uniq; print('rooted isomorphism types',len(L))
        if len(sys.argv)>3: random.seed(1); random.shuffle(L); L=L[:int(sys.argv[3])]
    for G,x in L:
        t,o=solve(G,x); cnt[t]+=1
        if BUILD and o is not None:
            assert o[0]==x and sorted(o)==sorted(G)
            f=flexible(G,o)
            tested[t]+=1
            if not f: bad+=1; print('NOT FLEXIBLE',t,o,sorted(G.edges()))
    for k in sorted(cnt): print('%7d  %s%s'%(cnt[k],k,'   orders tested %d'%tested[k] if BUILD else ''))
    print('total',sum(cnt.values()),'uses of lem:pair',dict(STAT),'non-flexible orders',bad)
    if bad: raise AssertionError('non-flexible orders')
main()
