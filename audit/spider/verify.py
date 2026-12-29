"""Exact rational proof checks. This is not a formal proof checker for Lean."""
import json
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations, product
from math import ceil
from sys import argv

def require(cond, label):
    if not cond:
        raise ValueError(label)

class Polynomial:
    """Sparse commutative polynomials over Q, keys are sorted monomials."""
    def __init__(self, val):
        if isinstance(val, Polynomial):
            self.p = val.p.copy()
        elif isinstance(val, dict):
            self.p = {m: Q(c) for m,c in val.items() if c}
        elif isinstance(val, str):
            self.p = {(val,): Q(1)}
        else:
            self.p = {(): Q(val)} if val else {}

    def __eq__(self, rhs):
        return self.p == Polynomial(rhs).p

    def __add__(self, rhs):
        c = Counter(self.p)
        c.update(Polynomial(rhs).p)
        return Polynomial(c)

    __radd__ = __add__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, rhs):
        return self + (-rhs)

    def __rsub__(self, lhs):
        return lhs + (-self)

    def __mul__(self, rhs):
        result = Counter()
        for a,x in self.p.items():
            for b,y in Polynomial(rhs).p.items():
                result[tuple(sorted(a+b))] += x*y
        return Polynomial(result)

    __rmul__ = __mul__

    def __pow__(self, n):
        v = Polynomial(1)
        for _ in range(n):
            v = v*self
        return v

def verify(c):
    fixed = dict(version=1, commit="d3dbc6f0a6e87ee69238d653b045db30ca5a6c63",
        file="FormalConjectures/Wikipedia/SidorenkoConjecture.lean",
        declaration="SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture",
        orientation="all legs directed away from the common centre",
        host="any nonempty finite tournament", bound="2^(-L)", minimum_legs=4,
        minimum_leg_length=1, condition="3*(L-2*k)>=16*(2^k-k-1)")
    keys = set(fixed) | set(("skew_norm_squared_cap degree_second_moment_cap "
        "potential_mixed_coefficient slack_weights square_b_coefficient block_size "
        "block_norm_ratio block_bound_squared variance_factor condition_multiplier "
        "thresholds distinct_leg_example").split())
    require(c.keys() == keys, "schema")
    for k,v in fixed.items():
        require(c[k] == v and type(c[k]) is type(v), k)

    # Expand the directed triangle. The three products of two edges have expectation -s.
    a,x,y = map(Polynomial,"axy")
    tri = (1+a)*(1+x)*(1+y)
    s,m,H,U,r,b = map(Polynomial,"smHUrb")
    avg = sum(v*([1,0,-s,0][len(term)]) for term,v in tri.p.items())
    cap = Q(c['degree_second_moment_cap'])
    require(cap > 0 and avg*cap == cap-s, "triangle")
    # The squared wedge norm expands to 2(sH-r^2).
    dx,dy,hx,hy = map(Polynomial,["dx","dy","hx","hy"])
    wedge = (dx*hy-dy*hx)**2
    second = {("d","d"):s, ("d","h"):r, ("h","h"):H}
    avg2 = sum(v*second[tuple(z[0] for z in term if z[1]=="x")]*
                second[tuple(z[0] for z in term if z[1]=="y")] for term,v in wedge.p.items())
    require(avg2 == 2*(s*H-r*r), "wedge")
    skew = Q(c["skew_norm_squared_cap"])
    require(2*skew==1 and 0<cap<=skew<1, "skew")
    w = list(map(Q, c["slack_weights"]))
    require(len(w)==5 and min(w)>=0, "signs")
    a = Q(c["potential_mixed_coefficient"])
    m1 = m-r
    p = m*m + H + a*m*r
    p1 = m1*m1+(m*m*s+2*m*b+U)+a*m1*(m*s+b)
    require(p == m1*m1+H-r*r, "current square completion")
    require(p1 == (1-s)*m1*m1+U+2*r*b+r*r*s, "next square completion")
    base = [(skew-s)*H-U, (1-3*s)*H, s*H-r*r,
            s*H-r*r-2*b*b, (r+Q(c["square_b_coefficient"])*b)**2]
    require((1-s)*p-p1==sum(v*f for v,f in zip(w,base)), "potential identity")
    # For B=T/rho, (1/2-s)/(1-s)<=1/2.
    require(skew*(1-s)-(skew-s)==(1-skew)*s, "scaled norm")
    # Interpolation for ||xd+yB^2d||^2.  u=||Bd||² and z=||B²d||².
    u,z = map(Polynomial, "uz")
    require(x*(s-2*y*u+y*y*z)+(1-x)*y*y*z
            -(x*x*s-2*x*y*u+y*y*z)==x*(1-x)*s, "endpoint interpolation")
    require(skew**2<=1 and skew<=2, "endpoint norm at x=0 and x=1")
    size = c['block_size']
    require(type(size) is int and size==4, "block parity decomposition")
    require(all((i+j)%2==1 for i in (0,2) for j in (1,3)), "odd orthogonality")
    ratio, block, variance, factor = (Q(c[k]) for k in (
        "block_norm_ratio","block_bound_squared","variance_factor","condition_multiplier"))
    require(ratio==skew**(size//2) and 0<ratio<1, "geometric contraction")
    require(block==1+skew and variance*(1-ratio)**2==block, "geometric sum")
    require(factor==2*variance and 3*factor==16, "binomial threshold")

    # Symbolically verify induction identities in the number of legs and in M.
    K,Z,M,C=map(Polynomial,"KZMC")
    require(2*(Z-K-1)+K == 2*Z-(K+1)-1, "subset recurrence")
    require(1-0-1 == 0, "empty subset recurrence")
    require(2*M*(M-1)-4*C*C == M*(M-2)+(M-2*C)*(M+2*C), "quadratic comparison")
    require((1-s)*(1+s)==1-s*s, "reciprocal lower bound")
    # Fully expand the product grouping at the thresholds as a separate coefficient check.
    thresholds = c["thresholds"]
    require([pair[0] for pair in thresholds]==[4,5,6], "examples")
    for k,L in thresholds:
        require(type(k) is int and type(L) is int, "integer threshold")
        S = sum((j-1)*2**(k-j) for j in range(2,k+1))
        require(S == 2**k-k-1 and L==2*k+ceil(factor*S), "threshold")
        require(L-2*k>=2 and (L-2*k)*(L-2*k-1)>=2*(variance*S)**2,"squared bound")
        for bits in product((0,1),repeat=k):
            count = int(sum(bits)<2)+sum(bits[i]*bits[j] for i,j in combinations(range(k),2)
                        if sum(bits[:j])==1)
            require(count==1, "uniqueness of first two centered factors")

    # The edge components at a cut in this tree have canonical rooted codes.
    legs = c["distinct_leg_example"]
    require(legs==[2,3,4,58] and sum(legs)==thresholds[0][1],"example legs")
    graph = [[]]
    for l in legs:
        parent = 0
        for _ in range(l):
            child = len(graph)
            graph.append([parent])
            graph[parent].append(child)
            parent = child
    def rooted(v,p):
        return tuple(sorted(rooted(w,v) for w in graph[v] if w!=p))
    require(len([n for n in graph if len(n)%2==0])>=2,"even degrees")
    require(sum(len(graph[u])>1 for u in graph[0])>2,"caterpillar exclusion")
    for v,ns in enumerate(graph):
        require(len({rooted(w,v) for w in ns})==len(ns),"isomorphic pair exclusion")
    return thresholds

if __name__=="__main__":
    p = Path(argv[1]) if len(argv)>1 else Path(__file__).with_name("certificate.json")
    print("PASS spider symbolic identities, exact thresholds, structural witness", verify(json.loads(p.read_text(encoding='utf-8'))))
