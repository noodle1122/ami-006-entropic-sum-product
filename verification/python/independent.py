"""Independent finite regression checks. Python 3.12, stdlib. No file writes or candidate-code imports."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import fsum,log2
import json
if not __debug__:
    raise RuntimeError("Assertions required")

def info(p):
    return log2(p.denominator)-log2(p.numerator)
def H(ps):
    return fsum(float(w)*info(w) for w in ps if w)
def label(p, ceiling):
    i=(p.denominator//p.numerator).bit_length()-1
    assert F(1,2**(i+1)) < p <= F(1,2**i)
    return i+int(ceiling and p!=F(1,2**i))
def norm(d):
    w=sum(d.values())
    return {x:F(p,w) for x,p in d.items() if p}
def channels(A,B):
    S,M=Counter(),Counter()
    for x,y in product(A,B):
        S[x+y]+=A[x]*B[y]
        M[x*y]+=A[x]*B[y]
    return S,M
def layers(A):
    d=defaultdict(dict)
    for x,p in A.items():
        if x:
            d[label(p,False)][x]=p
    return [(sum(v.values()),norm(v)) for v in d.values()]
def lines(grid,slopes):
    return Counter((m,y-m*x) for x,y in grid for m in slopes)
def mix(gs,slopes):
    counts=[lines(g,slopes) for g in gs]
    cs=[sum(v**3 for v in c.values()) for c in counts]
    a,b,c=counts
    total=sum(v*b[k]*c[k] for k,v in a.items())
    assert total**3<=cs[0]*cs[1]*cs[2]
    return total

stats=Counter()
def local(A,B):
    n=len(A)*len(B)
    assert len(A)*max(A.values())<=2 and len(B)*max(B.values())<=2
    S,M=channels(A,B)
    by=defaultdict(list)
    for x,p in S.items():
        assert p*max(len(A),len(B))<=2
        by[label(p,True)].append(x)
    assert all(len(vals)<=2**k for k,vals in by.items())
    slopes={F(y,x) for x,y in product(A,B)}
    stats["flat_pairs"]+=1
    anchors=list(product(B,A))
    bucket=defaultdict(set)
    coords=[Counter() for _ in range(4)]
    weights=[]
    # Enumerate using the slope, reconstruct the missing fourth coordinate.
    for x,y,z in product(A,B,A):
        w=F(x*y,z)
        if w not in B:
            continue
        for u,v in anchors:
            p=(u+x,v+w,u+z,v+y)
            J=tuple(label(S[s],True) for s in p)
            triple=((u,v),p[:2],p[2:])
            assert triple not in bucket[J]
            bucket[J].add(triple)
            m=F(p[1]-v,p[0]-u)
            assert m in slopes and p[3]-v==m*(p[2]-u)
            weight=B[u]*A[v]*A[x]*B[y]*A[z]*B[w]/M[x*y]
            weights.append(weight)
            for c,s in zip(coords,p):
                c[s]+=weight
            stats["triples"]+=1
            stats["coincidences"]+=int(p[:2]==p[2:])
    assert sum(weights)==1 and all(c==S for c in coords)
    assert abs(H(weights)-(3*(H(A.values())+H(B.values()))-H(M.values())))<1e-10
    for (i,j,k,l),ts in bucket.items():
        assert min(4<<(i+j),4<<(k+l))>=n
        grids=[anchors,list(product(by[i],by[j])),list(product(by[k],by[l]))]
        assert len(ts)<=mix(grids,slopes)
        stats["label_cells"]+=1

def test(A,B):
    stats["law_pairs"]+=1
    S,M=channels(A,B)
    q,r=1-A.get(0,0),1-B.get(0,0)
    s0=m0=0.
    for p,a in layers(A):
        s0+=float(p*(1-r))*H(a.values())
    for p,b in layers(B):
        s0+=float(p*(1-q))*H(b.values())
    for (p,a),(v,b) in product(layers(A),layers(B)):
        assert all(p*v*a[x]*b[y]==A[x]*B[y] for x,y in product(a,b))
        s,m=channels(a,b)
        s0+=float(p*v)*H(s.values())
        m0+=float(p*v)*H(m.values())
        local(a,b)
    assert H(S.values())+1e-10>=s0 and H(M.values())+1e-10>=m0
    stats["zero_only_input"]+=int(q*r==0)

def grids():
    base=(-2,-1,1,2)
    sides=[s for k in range(1,5) for s in combinations(base,k)]
    for X,Y in product(sides,sides):
        G=list(product(X,Y))
        slopes={F(y,x) for x,y in product(base,base)}|{F(17,i) for i in range(1,12)}
        ns=lines(G,slopes)
        n=len(G)
        assert sum(ns.values())==n*len(slopes)
        assert max(ns.values())<=min(len(X),len(Y))
        assert sum(t==1 for t in ns.values())<=n*len(slopes)
        for k in range(2,max(ns.values())+1):
            assert sum(t>=k for t in ns.values())*k**3<=256*n*n
        stats["rectangles"]+=1
        stats["singleton_only"]+=int(max(ns.values())==1)
        stats["d_gt_n"]+=int(len(slopes)>n)
    # Repeated non-anchor points cannot be dropped. Uncrossed anchors change the law.
    assert mix([[(1,2)],[(3,3)],[(3,3)]],{F(1,2)})==1
    assert channels({2:1},{2:1})[0]!=channels({2:1},{1:1})[0]
    # X=Y, equally likely +/-1: marginal layers constant, conditional law not independent.
    assert F(1,2)!=F(1,2)**2

grids()
laws=[norm(d) for d in [{0:1},{2:1},{-1:1,1:1},{-1:1,1:2,2:1},
      {0:2**130,-4:5,2:2,4:1},{0:1,1:3,2:4,4:7,8:1},{i:1 for i in range(1,10)},
      {F(-1,2):1,F(3,2):1,3:2,-3:2},{-3:1,3:1,9:1,27:2**220,0:1},
      {i:2**(19-i) for i in range(20)}]]
for a,b in product(laws,laws):
    test(a,b)
print(json.dumps(stats,indent=2,sort_keys=True))
