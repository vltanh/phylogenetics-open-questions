"""Exact finite-rate Yule anomaly lower bounds (standard library only).

The moment/max recurrences use O(n^2) integer arithmetic operations. The optional
full histogram is more expensive and is not claimed polynomial-time.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, isqrt
from collections import defaultdict
import argparse, json


def tables(n):
    """M[k]=max rankings, A[k]=(k-1)! E[rankings], with one witness."""
    M=[0,1]; A=[0,1]; witness=[None,0]
    for k in range(2,n+1):
        terms=[(comb(k-2,j-1)*M[j]*M[k-j],j) for j in range(1,k)]
        best,j=max(terms)
        M.append(best)
        A.append(sum(comb(k-2,j-1)**2*A[j]*A[k-j] for j in range(1,k)))
        witness.append((witness[j],witness[k-j]))
    return M,A,witness


def root_cdf_rational(n,a):
    """CDF polynomial with survival replaced by its rational upper envelope."""
    a=Q(a)
    assert n>=3 and a>=0
    return a**(n-2)*(a+n-1)/(1+a)**(n-1)


def moment_bound(n,rate,K):
    """A fully rational lower bound, valid for 1 <= K < M[n], rate >= 0."""
    rate=Q(rate)
    M,A,_=tables(n)
    assert n>=4 and rate>=0 and 1<=K<M[n]
    mean=Q(A[n],factorial(n-1))
    weight=max(Q(0),1-(mean-1)/K)
    a=rate*Q(M[n]-K,comb(n,2)*M[n])
    return weight*root_cdf_rational(n,a)


def grid_bound(n,rate,grid=32):
    """Choose the best of at most grid rational thresholds; no M[n]-sized scan."""
    M,A,_=tables(n)
    choices=sorted({max(1,min(M[n]-1,(M[n]*j)//grid)) for j in range(1,grid)})
    value,K=max((moment_bound(n,rate,k),k) for k in choices)
    return {'n':n,'rate':str(Q(rate)),'threshold':K,'max_rankings':M[n],
            'mean_rankings':str(Q(A[n],factorial(n-1))),
            'lower_bound':str(Q((value.numerator*10**18)//value.denominator,10**18)),'decimal':float(value),'thresholds_checked':len(choices)}


@lru_cache(None)
def histogram(n):
    """Exact Yule probability distribution of the number of labeled rankings."""
    if n==1:return {1:Q(1)}
    out=defaultdict(Q)
    for k in range(1,n):
        c=comb(n-2,k-1)
        for a,p in histogram(k).items():
            for b,q in histogram(n-k).items():
                out[c*a*b]+=p*q/(n-1)
    return dict(out)


def histogram_bound(n,rate):
    M=max(histogram(n));rate=Q(rate)
    return sum(p*root_cdf_rational(n,rate*Q(M-h,comb(n,2)*M))
               for h,p in histogram(n).items() if h<M)


def tree_stats(t):
    """Leaf count and ranking count for a nested binary tree (labels arbitrary)."""
    if not isinstance(t,(tuple,list)):return 1,1
    a,h=tree_stats(t[0]);b,k=tree_stats(t[1])
    return a+b,comb(a+b-2,a-1)*h*k


def height_certificate(t,height):
    """Exact conservative certificate C_n H < 1-r(T)/M_n; no transcendental calls."""
    n,h=tree_stats(t);M,_,w= tables(n)
    margin=1-Q(h,M[n])-comb(n,2)*Q(height)
    return {'taxa':n,'rankings':h,'max_rankings':M[n],
            'certificate_margin':str(margin),'certified_anomalous':margin>0,
            'rival_shape':w[n] if margin>0 else None}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('n',type=int);p.add_argument('rate',type=Q)
    p.add_argument('--grid',type=int,default=32)
    p.add_argument('--histogram',action='store_true')
    p.add_argument('--refined',action='store_true')
    p.add_argument('--log-steps',type=int,default=16)
    p.add_argument('--exp-steps',type=int,default=64)
    args=p.parse_args()
    if args.n<4 or args.rate<0 or args.grid<2 or args.log_steps<1 or args.exp_steps<1:
        p.error('require n >= 4, rate >= 0, grid >= 2, and positive refinement steps')
    result=(refined_grid_bound(args.n,args.rate,args.grid,args.log_steps,args.exp_steps)
            if args.refined else grid_bound(args.n,args.rate,args.grid))
    if args.histogram:
        h=histogram_bound(args.n,args.rate)
        result.update(histogram_lower_bound=str(Q((h.numerator*10**18)//h.denominator,10**18)),histogram_decimal=float(h),
                      histogram_states=len(histogram(args.n)))
    print(json.dumps(result,indent=2))



def linear_log_ratio_bracket(theta,steps=16):
    """Rational lower/upper bounds for log(1/theta), with exact width."""
    theta=Q(theta)
    assert 0<theta<=1 and steps>=1
    delta=(1-theta)/steps
    points=[theta+i*delta for i in range(steps+1)]
    lower=sum(1-points[i]/points[i+1] for i in range(steps))
    upper=sum(points[i+1]/points[i]-1 for i in range(steps))
    assert upper-lower==(1-theta)**2/(steps*theta)
    return lower,upper



def factor_ratio(theta,steps=8):
    """A telescoping positive factorization with each factor at most two."""
    theta=Q(theta)
    assert 0<theta<=1 and steps>=1
    ratios=[];left=theta
    while left<1:
        right=min(Q(1),2*left)
        points=[left+(right-left)*i/steps for i in range(steps+1)]
        ratios.extend(points[i+1]/points[i] for i in range(steps))
        left=right
    p=Q(1)
    for r in ratios:p*=r
    assert p==1/theta and all(1<=r<=2 for r in ratios)
    return ratios


def log_ratio_bracket(theta,steps=8):
    ratios=factor_ratio(theta,steps)
    return sum(1-1/r for r in ratios),sum(r-1 for r in ratios)


def root_cdf_survival(n,z):
    assert n>=3 and 0<=z<=1
    return (1-z)**(n-2)*(1+(n-2)*z)


def certificate_cdf_bracket(n,rate,theta,log_steps=16,exp_steps=64):
    """Exact rational enclosure of the analytic height-certificate probability."""
    rate=Q(rate);theta=Q(theta)
    lo,hi=log_ratio_bracket(theta,log_steps)
    a=rate*lo/comb(n,2);b=rate*hi/comb(n,2)
    assert a>=0 and exp_steps>=1
    # (1+a/J)^(-J) >= exp(-a), while (1-b/J)^J <= exp(-b).
    upper_survival=(1+a/exp_steps)**(-exp_steps)
    lower_survival=(1-b/exp_steps)**exp_steps if b<=exp_steps else Q(0)
    return root_cdf_survival(n,upper_survival),root_cdf_survival(n,lower_survival)


def refined_moment_bound(n,rate,K,log_steps=16,exp_steps=64):
    M,A,_=tables(n)
    assert 1<=K<M[n]
    mean=Q(A[n],factorial(n-1))
    # Integer histories sharpen the ordinary Markov inequality.
    weight=max(Q(0),1-(mean-1)/K)
    if weight==0:return Q(0),Q(0)
    lo,hi=certificate_cdf_bracket(n,rate,Q(K,M[n]),log_steps,exp_steps)
    return weight*lo,weight*hi


def refined_grid_bound(n,rate,grid=32,log_steps=16,exp_steps=64):
    M,A,_=tables(n)
    choices=sorted({max(1,min(M[n]-1,(M[n]*j)//grid)) for j in range(1,grid)} |
                   {max(1,M[n]//(2**j)) for j in range(1,M[n].bit_length()+1)} |
                   {min(M[n]-1,isqrt((A[n]*M[n])//factorial(n-1))+1)})
    value,K=max((refined_moment_bound(n,rate,k,log_steps,exp_steps)[0],k) for k in choices)
    return {'n':n,'rate':str(Q(rate)),'threshold':K,'max_rankings':M[n],
            'mean_rankings':str(Q(A[n],factorial(n-1))),
            'lower_bound':str(Q((value.numerator*10**18)//value.denominator,10**18)),'decimal':float(value),
            'thresholds_checked':len(choices),'log_steps':log_steps,'exp_steps':exp_steps}

if __name__=='__main__':main()
