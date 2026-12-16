"""Finite adversarial checks for the crossed-anchor proof.

Python 3.10+ standard library, deterministic, no network, no solver.
Run python -B adversarial_checks.py, or pass --check to compare the JSON.
All structural tests, counts and strict comparisons use integers / rationals.
They are NOT a proof of the asymptotics, of the real incidence theorem,
or of the countable-support limit. They are not a Lean verification.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
import argparse
import json

if not __debug__:
    raise RuntimeError("Run without -O, since assertions are the tests.")


def law(values, weights=None):
    values = list(values)
    if weights is None:
        weights = [1]*len(values)
    weights = list(weights)
    assert len(values)==len(weights)==len(set(values)) and min(weights)>=0
    den = sum(weights)
    assert den > 0
    return {F(x):F(w,den) for x,w in zip(values,weights) if w}


def level(p, upper=False):
    """ceil/floor(-log_2 p) using exact comparisons, including p=1."""
    a,b=p.numerator,p.denominator
    if upper:
        k=((b-1)//a).bit_length()
        assert (1<<k)*a >= b and (k==0 or (1<<(k-1))*a < b)
    else:
        k=(b//a).bit_length()-1
        assert (1<<k)*a <= b < (2<<k)*a
    return k


def parts(D,stats):
    """First handle zero, then split each nonzero law *separately*."""
    q=1-D.get(0,0)
    if not q:
        assert D=={0:1}
        return []
    groups=defaultdict(dict)
    for x,p in D.items():
        if x:
            k=level(p/q)
            stats["max_input_label"]=max(stats["max_input_label"],k)
            groups[k][x]=p/q
    out=[]
    for k,g in groups.items():
        n=len(g)
        assert n < 2<<k and max(g.values()) < 2*min(g.values())
        r=sum(g.values())
        J={x:p/r for x,p in g.items()}
        assert max(J.values())*n<=2 and sum(J.values())==1
        out.append((q*r,J))
    assert sum(u for u,_ in out)==q
    return out


def grid(H,V,slopes,D,stats):
    """Return actual (slope, intercept) multiplicities and cubic moment."""
    n,d=len(H)*len(V),len(slopes)
    assert d>0 and 0 not in slopes and n>0 and D>=max(n,d)
    hits=Counter((m,y-m*x) for m in slopes for x in H for y in V)
    assert sum(hits.values())==n*d
    freq=Counter(hits.values())
    assert max(freq)**2<=n
    for j in range(1,((n.bit_length()-1)//2)+1):
        k=1<<j
        assert sum(c for v,c in freq.items() if v>=k)*k**3 <= 288*n*n
        stats["rich_dyadic_bins"]+=1
    cubic=sum(c*k**3 for k,c in freq.items())
    assert cubic<=n*d+2304*n*n*((n.bit_length()-1)//2)
    assert cubic<=2048*D*D*(D.bit_length())
    stats["grids"]+=1
    stats["grids_smaller_than_slope_set"]+=int(n<d)
    stats["singleton_lines"]+=freq[1]
    return hits,cubic


def flat(A,B,stats):
    a,b=len(A),len(B)
    assert a*max(A.values())<=2 and b*max(B.values())<=2
    assert 0 not in A and 0 not in B
    AB={(x,y):px*py for x,px in A.items() for y,py in B.items()}
    sums,prods=Counter(),defaultdict(dict)
    for (x,y),p in AB.items():
        sums[x+y]+=p
        prods[x*y][x,y]=p
    slopes={y/x for (x,y) in AB}
    assert len(slopes)<=a*b and max(sums.values())*max(a,b)<=2
    J={s:level(p,True) for s,p in sums.items()}
    groups=defaultdict(set)
    for s,j in J.items():
        groups[j].add(s)
    for j,G in groups.items():
        assert len(G)<=1<<j and max(a,b)<=2<<j
    stats["flat_pairs"]+=1
    stats["negative_slope_pairs"]+=int(min(slopes)<0)
    stats["sum_zero_pairs"]+=int(0 in J)
    stats["distinct_product_fibers"]+=len(prods)
    pair1,pair2,base=Counter(),Counter(),Counter()
    coordinates=[Counter() for _ in range(4)]
    qcounts=Counter()
    seen=set()
    for z,fiber in prods.items():
        rz=sum(fiber.values())
        ztotal=F(0)
        for ((x1,y1),p1),((x2,y2),p2) in product(fiber.items(),repeat=2):
            pair_weight=p1*p2/rz
            ztotal+=pair_weight
            for (v,u),p0 in AB.items():  # V has law A, U has law B.
                mass=pair_weight*p0
                P=(u,v,u+x1,v+y2,u+x2,v+y1)
                assert P not in seen and mass>0
                seen.add(P)
                x,y,w,t=P[2:]
                assert (x-u,t-v,w-u,y-v)==(x1,y1,x2,y2)
                m=(y-v)/(x-u)
                assert m in slopes and m==(t-v)/(w-u)
                assert x1*y1==x2*y2==z
                # This exact likelihood factorization, plus marginals
                # below, certifies the entropy identity by taking logs.
                assert mass*rz == A[x1]*B[y1]*A[x2]*B[y2]*A[v]*B[u]
                pair1[x1,y1]+=mass
                pair2[x2,y2]+=mass
                base[v,u]+=mass
                for c,coord in zip(coordinates,P[2:]):
                    c[coord]+=mass
                qcounts[tuple(J[r] for r in P[2:])]+=1
                stats["coincident_nonanchor"]+=int((x,y)==(w,t))
        assert ztotal==rz
    assert pair1==pair2==base==AB and all(c==sums for c in coordinates)
    assert sum(qcounts.values())==len(seen)
    stats["ordered_lifts"]+=len(seen)
    k0,m0=grid(B,A,slopes,a*b,stats)
    grid_cache={}
    def g(i,j):
        if (i,j) not in grid_cache:
            grid_cache[i,j]=grid(groups[i],groups[j],slopes,4<<(i+j),stats)
        return grid_cache[i,j]
    for (i,j,k,l),size in qcounts.items():
        k1,m1=g(i,j)
        k2,m2=g(k,l)
        bound=sum(cnt*k1[line]*k2[line] for line,cnt in k0.items())
        assert size<=bound and bound**3<=m0*m1*m2
        stats["mixed_moment_tests"]+=1


def attack(D,E,stats):
    px,py=parts(D,stats),parts(E,stats)
    q,r=1-D.get(0,0),1-E.get(0,0)
    stats["input_pairs"]+=1
    stats["zero_certain"]+=int(q*r==0)
    stats["zero_partial"]+=int((0<q<1) or (0<r<1))
    assert q*r+q*(1-r)+(1-q)*r+(1-q)*(1-r)==1
    total=0
    for (u,A),(v,B) in product(px,py):
        total+=u*v
        flat(A,B,stats)
    assert total==q*r


def negative_controls():
    # An exact counterexample to dropping the lower-order error, NOT
    # a counterexample to the actual theorem.
    a=range(-3,4)
    out={}
    for label,op in [("sum",int.__add__),("product",int.__mul__)]:
        h=Counter(op(x,y) for x in a for y in a)
        K=prod(c**c for c in h.values())
        assert sum(h.values())==49
        assert K**11>7**392
        out[label]={"count_histogram":{str(k):v for k,v in Counter(h.values()).items()},
                    "K":str(K),"K^11 > 7^392":True}
    # Uniform {1,2}. A collision of two independent products is not
    # the posterior construction and would bias the product law.
    z=Counter(i*j for i in [1,2] for j in [1,2])
    assert F(z[2],4)==F(1,2)
    assert F(z[2]**2,sum(v*v for v in z.values()))==F(2,3)
    return {"seven_point_no_error_fails":out,
            "collision_shortcut_changes_probability_of_2":["1/2","2/3"]}


def main():
    stats=Counter()
    # Exhaust every nonempty support of a signed five-point universe,
    # then all nonempty signed three-point weight vectors over {0,1,2}.
    unif=[law(range(-2,3),bits) for bits in product([0,1],repeat=5) if any(bits)]
    weights=[law([-1,0,1],m) for m in product([0,1,2],repeat=3) if any(m)]
    for suite in (unif,weights):
        for D,E in product(suite,repeat=2):
            attack(D,E,stats)
    # Hand-selected asymmetric, signed, boundary and extreme tails.
    n=1<<1024
    hard=[law([-2,-1,1,2],[n-1,n,n+1,2*n]),
          law([0,-1,1,2],[(1<<250)-4,1,1,2]),
          law([F(-1,3),F(2,3),F(-4,3),F(4,3)],[n,2,1,n//2]),
          law([1,2,4,8,16],[2,3,4,5,6]),
          law([-3,-1,0,2,4],[2,2,2,1,1]),
          law([-3,-1,1,2],[1,2,4,9])]
    for D,E in product(hard,repeat=2):
        attack(D,E,stats)
    a=law([1]);b=law(range(1,32))
    attack(a,b,stats)
    attack(b,a,stats)
    assert stats["max_input_label"]>=1024 and stats["grids_smaller_than_slope_set"]>0
    return {"scope":"finite deterministic tests; not a theorem prover",
            "counts_with_multiplicity":dict(stats),"negative_controls":negative_controls()}


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    result=main()
    if parser.parse_args().check:
        assert result==json.loads(Path(__file__).with_name("checks.json").read_text("utf-8"))
        print("MATCH")
    else:
        print(json.dumps(result,indent=2,sort_keys=True))
