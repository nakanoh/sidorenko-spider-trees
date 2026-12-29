"""Exact homomorphism counts for three boundary cases on all small tournaments.
No import of the symbolic verifier and no use of the analytic estimate.
"""
from itertools import combinations
from math import prod

PATTERNS = ((1,2,3,4,5,157),(2,3,4,5,6,7,203),(1,2,3,4,5,6,7,148))

def count(n,mask):
    out=[[] for _ in range(n)]
    incoming=[[] for _ in range(n)]
    for pos,(i,j) in enumerate(combinations(range(n),2)):
        if (mask>>pos)&1:
            i,j=j,i
        out[i].append(j)
        incoming[j].append(i)
    # Extend directed walks from each possible image of the first vertex.
    # For a reversed leg only the edge incident to the centre is reversed.
    walk=[1]*n
    vectors={}
    needed={(l,i%2==0) for legs in PATTERNS for i,l in enumerate(legs,1)}
    for l in range(1,max(x for x,_ in needed)+1):
        if (l,True) in needed:
            vectors[l,True]=[sum(walk[y] for y in nbr) for nbr in incoming]
        walk=[sum(walk[y] for y in nbr) for nbr in out]
        if (l,False) in needed:
            vectors[l,False]=walk
    for legs in PATTERNS:
        L=sum(legs)
        hom=sum(prod(vectors[l,i%2==0][x] for i,l in enumerate(legs,1))
                for x in range(n))
        # All vertex images are allowed, including repetition across legs.
        if not 0<=hom*(1<<L)<=n**(L+1):
            raise ArithmeticError((n,mask,legs,hom))
        yield int(hom>0)

if __name__=="__main__":
    hosts=0
    positive=[0]*len(PATTERNS)
    for n in range(1,6):
        for mask in range(1<<(n*(n-1)//2)):
            hosts+=1
            for i,nonzero in enumerate(count(n,mask)):
                positive[i]+=nonzero
    if hosts!=1099 or not all(positive):
        raise RuntimeError("enumeration coverage")
    print("PASS balanced exhaustive integer counts",hosts,"hosts",
          hosts*len(PATTERNS),"pairs; positive counts by pattern",positive)
