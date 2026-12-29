"""Check 1: the explicit words of the section (two small strong systems, the paw with a leaf at its end,
the explicit system on the eight-vertex graph with two triangles, and small instances of the clique constructions)."""
import sys, os, itertools, subprocess, re
from collections import Counter
here=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(here,'..'))
import eppdc_check as ec
TEX=open(os.path.join(here,'..','..','parts','08_induction.tex')).read()
fails=0
def ok(c,msg):
    global fails
    print(('pass ' if c else 'FAIL ')+msg)
    if not c: fails+=1
P=ec.parse_word
def edges(s): return [tuple(int(c) for c in e) for e in s.split()]
def fam(n,E,words,relax=None):
    """words: dict name->tuple. names 'F','G' (positive starts at min vertex), 'L3','R3'. returns target partition or raises"""
    lo=min(min(e) for e in E); Es=ec.norm_edges(E); use=Counter(); end={}
    for nm,w in words.items():
        v,s=(lo,1) if nm in'FG' else (int(nm[1:]),-1 if nm[0]=='L' else 1)
        assert w[0]==v and ec.is_path(Es,w),(nm,w)
        assert all((x-v)*s>0 or (relax and relax(nm,x)) for x in w[1:]),(nm,w)
        for a,b in zip(w,w[1:]): use[frozenset((a,b))]+=1
        end.setdefault(w[-1],[]).append(nm)
    assert all(use[e]==2 for e in Es) and set(use)<=Es,(use)
    V={x for e in E for x in e}
    assert set(end)==V and all(len(p)==2 for p in end.values()),end
    mate={}
    for a,b in end.values(): mate[a]=b; mate[b]=a
    return mate
def family(n,E,base,choices,title,texwords=True):
    mats=[];cnt=0
    for combo in itertools.product(*choices):
        w=dict(base)
        for c in combo: w.update(c)
        w={k:P(x) for k,x in w.items()}
        assert len(w['F'])>1 and len(w['G'])>1
        mats.append(fam(n,E,w)); cnt+=1
    if texwords:
        for x in list(base.values())+[x for ch in choices for c in ch for x in c.values()]:
            ok(bool(re.search(r'(?<![0-9])%s(?![0-9])'%x,TEX)),'word %s of %s occurs in the tex file'%(x,title)) if not re.search(r'(?<![0-9])%s(?![0-9])'%x,TEX) else None
    ok(ec.family_flexible(mats)[0],'%s: %d members valid, family flexible (all exterior matchings)'%(title,cnt))
def swapFG(d): e=dict(d); e['F'],e['G']=d['G'],d['F']; return e
# diamond
family(4,edges('01 02 12 13 23'),{'R3':'3'},[
 [{'F':'0132','G':'021'},{'G':'0132','F':'021'}],
 [{'L1':'10','L2':'20','L3':'31'},{'L1':'1','L2':'20','L3':'310'}],
 [{'R1':'123','R2':'2'},{'R1':'12','R2':'23'}]],'strong diamond')
sp='12 13 14 15 '
tab={'square':('23 34 45 25',('152','1543','52314','23'),('152','15234','5413','23')),
'diamond':('23 25 34 35 45',('1532','1543','52314','253'),('1532','15234','5413','253')),
'paw':('23 34 35 45',('1532','1543','5314','23'),('1532','1534','5413','23'))}
for g,(E,c1,c2) in tab.items():
    rows=[dict(zip(('F','G','L5','R2'),c)) for c in (c1,c2)]
    family(5,edges(sp+E),{'L2':'21','R5':'5'},[[{'L3':'31','L4':'412'},{'L3':'312','L4':'41'}],
      [{'R3':'345','R4':'4'},{'R3':'34','R4':'45'}],[f(r) for r in rows for f in (dict,swapFG)]],'full contact, '+g)
rows=[{'F':'132','G':'154','R2':'243'},{'F':'1543','G':'1324','R2':'2'}]
family(5,edges('12 13 15 23 24 34 45'),{'L4':'4213','L5':'51','R5':'5'},[[{'L2':'21','L3':'32'},{'L2':'2','L3':'321'}],
      [{'R3':'345','R4':'4'},{'R3':'34','R4':'45'}],[f(r) for r in rows for f in (dict,swapFG)]],'paw meeting v in b,c,d')
def arm(n,E,st): 
    out=subprocess.run([here+'/armfam',str(n),E,st],capture_output=True,text=True).stdout.split(); return out
std=lambda n:' '.join('%d-%s %d+'%(v,'',v) for v in range(n))
# x,v,b,c,a with nontrivial a^-  and  x,v,b,c,a,d ; labels x..=0..
s5='0- 0+ 1- 1+ 2- 2+ 3- 3+ 4-! 4+'
r=arm(5,'01 12 13 23 24 34',s5); ok(r[2]=='1','x,v,b,c,a flexible with a^- nontrivial '+str(r))
r=arm(6,'01 12 13 23 24 34 45',std(6)); ok(r[2]=='1','x,v,b,c,a,d flexible (v misses d) '+str(r))
r=arm(6,'01 12 13 15 23 24 34 45',std(6)); ok(r[2]=='1','x,v,b,c,a,d flexible (v sees d) '+str(r))
# reserved five-vertex orders at n=7
for nm,E in (('x,y,u1,u2,w','01 12 13 23 24 34'),('x,y2,y1,u,w','01 02 12 13 23 34'),('x,y,u,w2,w (W independent)','01 12 23 24'),('x,y,u,w2,w (W an edge)','01 12 23 24 34')):
    r=arm(5,E,std(5)); ok(r[2]=='1','five retained vertices '+nm+' '+str(r))
# relaxed paw
base=dict(L0='0',R3='3')
paw=edges('02 12 13 23')
RP=[('02','1','1320','21','23','312'),('023','1','1320','21','2','312'),('021','1','1320','2','23','312'),('0213','1','1320','2','2','321'),
('02','1','132','21','23','3120'),('0231','1','12','2','23','3120'),('023','1','132','21','2','3120'),('0231','1','123','2','2','3120')]
SIG=[]
for r_ in RP:
    w=dict(base); w.update(zip(('R0','L1','R1','L2','R2','L3'),r_)); w={k:P(x) for k,x in w.items()}
    SIG.append((w,fam(4,paw,w,relax=lambda nm,x:nm=='R1' and x==0)))
ok(ec.family_flexible([m for _,m in SIG])[0],'relaxed paw: 8 systems flexible')
# eight vertices: w,p,t,q,y,a,b,x = 0..7
CL=[l.split('&') for l in '''0231&10&13&210&2&3&321&302
021&10&132&210&23&3&31&302
0231&10&132&210&2&3&3&3021
0231&10&13&210&2&3&32&3021
0321&10&132&201&2&3&3&3120
03&10&132&201&2&3&321&3120
0321&10&13&201&2&3&32&3120
032&10&13&201&2&3&321&3120'''.split('\n')]
up=lambda s:tuple(4+int(c) for c in s)
allm=[]
for yt in (0,1):
    E=edges('02 12 13 23 04 45 46 56 47 57 67 17 27 37'+(' 24' if yt else ''))
    mats=set()
    for opt in 'AB':
        for row in CL:
            names=['R4','L5','R5','L6','R6','R7','F','C']
            for S,_ in SIG:
                w={}
                for k in ('L0','L1','L2','L3'): w[k]=S[k]
                w['L4']=(4,)+S['R0']; w['L7']=(7,)+S['R1']
                cl=dict(zip(names,map(up,row)))
                if not yt:
                    w0,p0,t0,q0=(0,4),(1,7,2)+S['R2'][1:],(2,7),(3,7)
                    Pn,Pw,Qn,Qw='R0',(0,4),'R2',(2,7)
                else:
                    p0=(1,7,2)+S['R2'][1:]; Pn,Pw,Qn,Qw='R2',(2,4),'R0',(0,4,2,7)
                w['R1']=p0
                if opt=='A':
                    w[Qn]=Qw+(3,)+S['R3'][1:]; w[Pn]=Pw+cl['F']
                else:
                    w[Pn]=Pw+(7,3)+S['R3'][1:]; w[Qn]=Qw+cl['F'][1:]
                w['R3']=(3,7)+cl['C'][1:]
                for k in names[:6]: w[k]=cl[k]
                m=fam(8,E,w); mats.add(tuple(sorted(m.items())))
    ok(len(mats)>0,'eight vertices, yt=%d: %d explicit families valid (words, edges, ends)'%(yt,2*8*8))
    nm=sorted(dict(next(iter(mats)))); ix={a:i for i,a in enumerate(nm)}
    L=[[ix[dict(m)[a]] for a in nm] for m in mats]
    allm.append(L)
with open(os.environ.get('TMPDIR','/tmp')+'/eight.txt','w') as f:
    for L in allm:
        f.write('%d\n'%len(L)); [f.write(' '.join(map(str,r))+'\n') for r in L]
    
r=subprocess.run([here+'/listflex',f.name],capture_output=True,text=True).stdout.split()
ok(r==['1','1'],'eight vertices: explicit list closes all 2027025 exterior matchings, both graphs '+str(r))
# clique constructions, smallest instances: existence of the orders stated in the proposition
def K(vs,miss=()): return ' '.join('%d%d'%(a,b) for a,b in itertools.combinations(vs,2) if (a,b) not in miss)
for m in (4,5): ok(arm(m+1,K(range(m+1),{(0,m)}),std(m+1))[2]=='1','(i) m=%d'%m)
for m in (4,5):
    for d in range(1,m):
        good=False
        for N in itertools.combinations(range(1,m),d):   # m misses 0
            if arm(m+1,K(range(1,m+1))+' '+' '.join('0%d'%i for i in N),std(m+1))[2]=='1': good=True;break
        ok(good,'(ii) m=%d d=%d with a non-neighbour last'%(m,d))
for k in (3,4):
    rest=' '.join('%d- %d+'%(v,v) for v in range(1,k+1))
    for d in range(2,k+1):
        g=False
        for N in itertools.combinations(range(1,k),d-1):
            E=K(range(1,k+1))+' '+' '.join('0%d'%i for i in N+(k,))
            fl='0+!@%d 0+! '%k if (d==k or k==4) else '0+! 0+! '
            if arm(k+1,E,fl+rest)[2]=='1': g=True;break
        ok(g,'(iii) |Y|=%d, d=%d'%(k,d))
ok(arm(4,K(range(4)),'0+>3 0+>3 1- 1+ 2- 2+ 3- 3+')[2]=='1','(iii) |Y|=3 complete, both starts begin with vx')
print('failures',fails)
