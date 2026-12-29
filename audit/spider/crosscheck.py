"""Independent integer walk counts; not a verifier for the unbounded theorem."""
from itertools import combinations
from math import prod
from random import Random

examples = [(2,3,4,58),(1,1,1,64),(16,17,17,17),
            (2,3,4,5,135), (1,2,3,4,5,301)]

def check(predicate, label):
    if not predicate:
        raise ArithmeticError(label)

def check_host(A,q,eg,discrete):
    n = len(A)
    D = n*q
    R = n*D**2
    d = [sum(row)-D for row in A]
    s = sum(a*a for a in d)
    t = R-s
    check(sum(d)==0 and 3*s<=R, "degree moments")
    target = set(j for legs in eg for j in legs)
    v = v0 = [1]*n
    V,W = {},{}
    potential = n*n*D
    for l in range(1,max(target)+1):
        v = [sum(a*b for a,b in zip(row,v)) for row in A]
        if discrete:
            v0 = [sum(v0[j] for j in range(n) if row[j]==2) for row in A]
        tot = sum(v)
        new = D*n*sum(a*a for a in v)-2*tot*sum(a*b for a,b in zip(d,v))
        check(0<=R*new<=t*D**2*potential, "potential contraction")
        potential = new
        if l in target:
            V[l],W[l] = v,v0
            # s/R is the second moment; t/R is rho^2.
            scale = (n*D**l)**2
            check(tot*tot*R**(l-1)<=scale*t**(l-1),"mean")
            Hnum = sum((n*a-tot)**2 for a in v)
            check(3*Hnum*t*R**(l-1)<=8*s*t**(l-1)*n*scale,"variance")
            check(max(v)**2*t*t*R**l<=4*D**(2*l)*t**l*R**2, "pointwise bound")
    for legs in eg:
        L = sum(legs)
        looped = sum(prod(V[l][i] for l in legs) for i in range(n))
        check(looped<=n*D**L,"outward spider")
        if discrete:
            count = sum(prod(W[l][i] for l in legs) for i in range(n))
            check(2**L*count<=looped, "original loop-free tournament")
    return len(eg)

if __name__=="__main__":
    hosts = cases = 0
    for n in range(1,6):
        pairs = list(combinations(range(n),2))
        for m in range(2**len(pairs)):
            A = [[1]*n for _ in range(n)]
            for b,(i,j) in enumerate(pairs):
                A[i][j] = 2*((m>>b)&1)
                A[j][i] = 2-A[i][j]
            hosts += 1
            cases += check_host(A,1,examples[:3],True)
    print("PASS spider exhaustive small tournaments",hosts,"host-pattern pairs",cases)
    rng = Random(150028)
    for b in range(40):
        n,q = 6+b%9,11
        A = [[q]*n for _ in range(n)]
        for i,j in combinations(range(n),2):
            a = [rng.randrange(2*q+1), 0, q, q+rng.choice((-1,0,1))][b%4]
            A[i][j],A[j][i] = a,2*q-a
        check_host(A,q,examples,False)
    print("PASS spider weighted tests",40*len(examples))
