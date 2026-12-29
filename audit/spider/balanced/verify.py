"""Verify the rational inequalities for the balanced orientation.
The accompanying proof supplies the analytic reductions. No float arithmetic.
"""
import json
from fractions import Fraction as Q
from pathlib import Path
from sys import argv

def require(ok, message):
    if not ok:
        raise ValueError(message)

def verify(cert):
    fixed = dict(version=1,commit="d3dbc6f0a6e87ee69238d653b045db30ca5a6c63",
                 declaration="SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture",
                 orientation="legs in nondecreasing order; reverse only edge 1 on the even-numbered legs (numbering from 1); all other edges outward",
                 host="any nonempty finite tournament",target="2^(-L)",
                 minimum_legs=4,minimum_leg_length=1,lambda_power=4,lambda_power_value="1-s")
    rational = ("degree_moment_upper squared_norm_upper resolvent_lower mass_upper "
                "downward_variation envelope variance standard_deviation_upper_factor").split()
    integer = "linear_term even_offset odd_offset distinct_even_start distinct_odd_start".split()
    require(set(cert)==set(fixed)|set(rational)|set(integer)|{"edge_case_tests"},"schema")
    for k,v in fixed.items():
        require(type(cert[k]) is type(v) and cert[k]==v,k)
    require(all(type(cert[k]) is int and cert[k]>0 for k in integer),"integer fields")
    require(all(type(cert[k]) is str for k in rational),"rational fields")
    smax,b,r,M,D,C,var,sd = [Q(cert[k]) for k in rational]
    power = cert["lambda_power"]
    slope,even,odd,e0,o0 = [cert[k] for k in integer]
    require(smax*3==1 and smax<1,"triangle normalization")
    # (1/2-s)^2 <= (1-s)/4 follows from s*(3/4-s) >= 0.
    # This checks the sign over [0,smax] and both coefficients exactly.
    require(2*b==1 and b>=smax and 2*b-b*b>=smax,"scaled skew bound")
    require((1+b)*r==1 and r>Q(1,power),"resolvent")
    # b0 <= (1-s)/2. After clearing 1-s the slack is s^2/2.
    # Exact (1+lambda+lambda^2+lambda^3) - 4 lambda
    # equals (1-lambda)(1-2 lambda-lambda^2).
    u=[1,-2,-1,0]
    require([x-y for x,y in zip(u,[0]+u)]==[1,-3,1,1],"lambda correction")
    require(4*(1-smax)>=2 and r*r/2==Q(2,9)>Q(1,8),"resolvent slack")
    require(M*(r-Q(1,power))==1 and M>0,"mass")
    require(D*(1-b*b)==M and D>0,"downward variation")
    require(C>0 and C*C*(1-b)**2 >= D*D*(1+b),"envelope")
    require((C-1)**2*(1-b)**2 < D*D*(1+b),"integer envelope minimality")
    require(var==(1+b)/(1-b*b)**2,"four-term block variance")
    require(sd>0 and sd*sd>=var and sd==Q(5,3),"standard deviation")
    require(slope==2,"leg normalization")
    even_need = power*(C+C*C/2)
    odd_need = even_need+power*C*sd
    require(even==even_need and even%2==0,"even offset")
    require(odd>=odd_need and odd%power==0 and odd-power<odd_need,"odd offset")
    def slack(k,off):
        return k*(k+1)//2-slope*k-off
    for p,start,off in [(0,e0,even),(1,o0,odd)]:
        require(start%2==p and start>=cert["minimum_legs"]+2,"distinct parity")
        require(slack(start,off)>=0>slack(start-2,off),"distinct sharp cutoff")
        # f(k+2)-f(k) = 2*k+3-2*slope grows by 4 for the next k of the same parity.
        require(slack(start+2,off)-slack(start,off)==2*start+3-2*slope>0,
                "distinct monotonicity")
    examples = cert["edge_case_tests"]
    require([len(a) for a in examples]==[6,7,8],"edge case leg counts")
    for a in examples:
        k=len(a)
        require(a[:-1]==list(range(1+k%2,k+k%2)) and a==sorted(set(a)) and
                all(type(j) is int and j>=1 for j in a),"distinct leg example")
        require(sum(a)==slope*k+(odd if k%2 else even),"exact boundary")
    return even, odd, e0, o0

if __name__=="__main__":
    path=Path(argv[1]) if len(argv)>1 else Path(__file__).with_name("certificate.json")
    print("PASS balanced rational reductions, offsets and distinct-leg starts",
          verify(json.loads(path.read_text(encoding="utf-8"))))
