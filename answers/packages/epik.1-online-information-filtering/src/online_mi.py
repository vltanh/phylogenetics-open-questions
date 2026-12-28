#!/usr/bin/env python3
"""Certificate-aware EPIK-style online top-K feature selection.

All input probabilities are exact Fractions.  Every comparison of scaled MI
scores is mathematically exact: rigorous rational logarithm intervals are
used first; rational exponent products resolve equality or close cases.
No external library is needed.
"""
from fractions import Fraction as Q
from functools import lru_cache
from dataclasses import dataclass
from itertools import product
from math import gcd, lcm
import json
import sys
import heapq


def frac(x):
    return x if isinstance(x,Q) else Q(x)

@lru_cache(maxsize=250000)
def log_positive_bound(x, terms):
    """Rational lower/upper bounds for ln(x), x>0, via artanh series.

    Reduce to t in [1,2) using powers of two; 0 <= z=(t-1)/(t+1) < 1/3.
    0 <= true 2*atanh(z) - truncated <= 2*z^(2N+1)/((2N+1)*(1-z^2)).
    """
    x=frac(x)
    if x<=0: raise ValueError('log requires positive rational')
    if x==1: return Q(0), Q(0)
    if x<1:
        a,b=log_positive_bound(1/x,terms)
        return -b,-a
    def unit_log(t):
        z=(t-1)/(t+1)
        term=z
        out=Q(0)
        for j in range(terms):
            out += 2*term/(2*j+1)
            term *= z*z
        remainder=2*term/( (2*terms+1) * (1-z*z))
        return out, out+remainder
    exp=x.numerator.bit_length()-x.denominator.bit_length()
    t = x / Q(2)**exp
    while t<1: exp-=1; t*=2
    while t>=2: exp+=1; t/=2
    l0,u0=unit_log(Q(2))
    lt,ut=unit_log(t)
    return exp*l0+lt, exp*u0+ut


class LogExpression:
    """A finite Q-linear combination of logs of positive Q arguments."""
    def __init__(self,terms=()):
        combine={}
        for c,x in terms:
            c,x=frac(c),frac(x)
            if x<=0: raise ValueError('log argument <=0')
            if c and x!=1:
                combine[x]=combine.get(x,Q(0))+c
        self.terms=tuple(sorted(((x,c) for x,c in combine.items() if c),key=lambda p:p[0]))
    def __add__(self,other):
        return LogExpression([(c,x) for x,c in self.terms]+[(c,x) for x,c in other.terms])
    def __sub__(self,other):
        return LogExpression([(c,x) for x,c in self.terms]+[(-c,x) for x,c in other.terms])
    def bounds(self,terms):
        lo=hi=Q(0)
        for x,c in self.terms:
            a,b=log_positive_bound(x,terms)
            if c>=0: lo+=c*a; hi+=c*b
            else: lo+=c*b; hi+=c*a
        return lo,hi
    def sign(self):
        if not self.terms: return 0
        # Rigorous adaptive log enclosures are fast whenever the gap is visible.
        for n in (2,4,8,12,20,32,48,72):
            lo,hi=self.bounds(n)
            if lo>0: return 1
            if hi<0: return -1
        # Exact comparator for rationally weighted logarithms.
        D=1
        for _,c in self.terms: D=lcm(D,c.denominator)
        num=den=1
        for x,c in self.terms:
            e=int(c*D)
            p,q=x.numerator,x.denominator
            if e<0: p,q=q,p; e=-e
            num *= pow(p,e)
            den *= pow(q,e)
            z=gcd(num,den)
            if z>1: num//=z; den//=z
        return (num>den)-(num<den)
    def cmp(self,other): return (self-other).sign()
    def __repr__(self): return ' + '.join(f'{c}*log({x})' for x,c in self.terms) or '0'


def mi_expr(s):
    s=tuple(map(frac,s)); B=len(s)
    if B<1 or min(s)<0: raise ValueError('nonnegative branch scores required')
    total=sum(s,Q(0))
    if not total: return LogExpression()
    return LogExpression((x,Q(B)*x/total) for x in s if x>0)


def upper_expr(lo,hi,vertex_limit=6,group_size=4):
    """Certified MI envelope on a score box.

    For small B: exact vertex maximum by joint convexity.
    For larger B: subadditivity + convex bounds on disjoint branch groups.
    """
    lo=tuple(map(frac,lo)); hi=tuple(map(frac,hi)); B=len(lo)
    if len(lo)!=len(hi) or any(not 0<=x<=y for x,y in zip(lo,hi)):
        raise ValueError('invalid score interval')
    if B<=vertex_limit:
        best=None
        for bits in product((0,1),repeat=B):
            v=[(hi[i] if bits[i] else lo[i]) for i in range(B)]
            candidate=mi_expr(v)
            if best is None or candidate.cmp(best)>0: best=candidate
        return best
    result=mi_expr(lo)
    for start in range(0,B,group_size):
        ind=list(range(start,min(B,start+group_size)))
        best=LogExpression()
        for bits in product((0,1),repeat=len(ind)):
            v=[Q(0) for _ in range(B)]
            for pos,bit in zip(ind,bits):
                if bit: v[pos]=hi[pos]-lo[pos]
            candidate=mi_expr(v)
            if candidate.cmp(best)>0: best=candidate
        result=result+best
    return result


@dataclass
class Stats:
    visited:int=0
    pruned:int=0
    completed:int=0
    examined_sublists:int=0
    score_bounds:int=0
    active_leaf:int=0


class OnlineMI:
    def __init__(self,profiles,k,epsilon=0,vertex_limit=6,group_size=4):
        """profiles[branch][ghost][alignment_column][symbol], all same m,sigma."""
        self.k=int(k);self.epsilon=frac(epsilon)
        if self.k<1 or self.epsilon<0:raise ValueError('k>=1 and epsilon>=0 required')
        self.profiles=tuple(tuple(tuple(tuple(map(frac,col)) for col in ghost) for ghost in branch)
                            for branch in profiles)
        if not self.profiles or any(not branch for branch in self.profiles):
            raise ValueError('at least one branch and ghost per branch')
        self.B=len(self.profiles)
        first=self.profiles[0][0]
        self.m=len(first)
        if not self.m: raise ValueError('nonempty alignment required')
        self.sigma=len(first[0])
        if self.sigma<1:raise ValueError('alphabet must be nonempty')
        for branch in self.profiles:
            for ghost in branch:
                if len(ghost)!=self.m:raise ValueError('alignment length mismatch')
                for col in ghost:
                    if len(col)!=self.sigma or any(v<0 for v in col) or sum(col,Q(0))!=1:
                        raise ValueError('each column must be a probability distribution')
        self.windows=[[(ghost,j) for ghost in branch for j in range(max(0,self.m-self.k+1))]
                      for branch in self.profiles]
        self.vertex_limit=int(vertex_limit);self.group_size=int(group_size)
        if self.vertex_limit<0 or self.group_size<1:raise ValueError('limits must be nonnegative')
        # Precompute exact suffix products of minima and maxima for each window.
        self.suffix=[]
        for branch in self.windows:
            ranges=[]
            for ghost,j in branch:
                mins=[Q(1)]*(self.k+1); maxs=[Q(1)]*(self.k+1)
                for d in range(self.k-1,-1,-1):
                    mins[d]=mins[d+1]*min(ghost[j+d]); maxs[d]=maxs[d+1]*max(ghost[j+d])
                ranges.append((ghost,j,mins,maxs))
            self.suffix.append(ranges)

    def bounds(self,prefix):
        d=len(prefix); lo=[]; hi=[]
        for branch in self.suffix:
            lower=upper=Q(0)
            for ghost,j,mins,maxs in branch:
                factor=Q(1)
                for t,a in enumerate(prefix): factor*=ghost[j+t][a]
                lower=max(lower,factor*mins[d]);upper=max(upper,factor*maxs[d])
            lo.append(max(lower,self.epsilon))
            hi.append(max(upper,self.epsilon))
        return tuple(lo),tuple(hi)

    def word_scores(self,w):
        lo,hi=self.bounds(w)
        assert lo==hi
        return hi

    def brute(self):
        out=[]
        for w in product(range(self.sigma),repeat=self.k):
            s=self.word_scores(w)
            if any(v>self.epsilon for v in s):out.append((w,mi_expr(s)))
        return sort_rank(out)

    def brute_top(self,K):
        ranked=[]
        for w in product(range(self.sigma),repeat=self.k):
            s=self.word_scores(w)
            if any(v>self.epsilon for v in s):insert_rank(ranked,(w,mi_expr(s)),K)
        return ranked

    def top(self, K):
        if not isinstance(K,int) or K<0:raise ValueError('K must be nonnegative integer')
        stats=Stats();best=[]
        if K==0:return [],stats
        def rec(prefix):
            stats.visited+=1
            lo,hi=self.bounds(prefix)
            stats.score_bounds+=1
            if not any(v>self.epsilon for v in hi):stats.pruned+=1;return
            # Any completion is bounded above by a convexity/subadditivity certificate.
            bound=upper_expr(lo,hi,self.vertex_limit,self.group_size)
            if len(best)>=K and bound.cmp(best[-1][1])<=0:
                # Lexicographic DFS: all remaining words have >= previous lex rank.
                stats.pruned+=1;return
            if len(prefix)==self.k:
                stats.completed+=1
                assert lo==hi
                stats.active_leaf+=1
                candidate=(prefix,mi_expr(hi))
                insert_rank(best,candidate,K)
                return
            for a in range(self.sigma):rec(prefix+(a,))
        if self.k>self.m:return [],stats
        rec(())
        return best,stats

    def ranked_iter(self,stats=None):
        """Yield all active words in exact descending MI, lexicographic ties.

        Best-first heap: every internal prefix's key is an admissible upper
        bound. A leaf key equals its exact MI, hence popped leaves are sorted.
        """
        if stats is None:stats=Stats()
        if self.k>self.m:return
        ticket=0
        def node(prefix):
            nonlocal ticket
            lo,hi=self.bounds(prefix)
            stats.visited+=1;stats.score_bounds+=1
            if not any(v>self.epsilon for v in hi):stats.pruned+=1;return None
            score=upper_expr(lo,hi,self.vertex_limit,self.group_size)
            lex=prefix+(0,)*(self.k-len(prefix))
            ticket+=1
            return _BoundNode(score,lex,len(prefix),ticket,prefix)
        root=node(())
        if root is None:return
        heap=[root]
        while heap:
            item=heapq.heappop(heap)
            if len(item.prefix)==self.k:
                stats.completed+=1;stats.active_leaf+=1
                yield item.prefix,item.bound
            else:
                for a in range(self.sigma):
                    child=node(item.prefix+(a,))
                    if child is not None:heapq.heappush(heap,child)

    def stream_top(self,K):
        if not isinstance(K,int) or K<0:raise ValueError('K must be nonnegative')
        stats=Stats();out=[]
        if K==0:return out,stats
        for pair in self.ranked_iter(stats):
            out.append(pair)
            if len(out)>=K:break
        return out,stats

    def tuple_budget_prefix(self,max_tuples):
        """EPIK-style database prefix: stop before first word that overflows.

        Cost model: one unit per stored (branch, score) tuple. Header/encoding
        overhead requires a user-supplied cost function in actual IPK.
        """
        if not isinstance(max_tuples,int) or max_tuples<0:
            raise ValueError('nonnegative integer budget required')
        stats=Stats();spent=0;out=[]
        for word,mi in self.ranked_iter(stats):
            cost=sum(x>self.epsilon for x in self.word_scores(word))
            if spent+cost>max_tuples:break
            spent+=cost;out.append((word,mi))
        return out,spent,stats


class _BoundNode:
    __slots__=('bound','lex','depth','ticket','prefix')
    def __init__(self,bound,lex,depth,ticket,prefix):
        self.bound=bound;self.lex=lex;self.depth=depth
        self.ticket=ticket;self.prefix=prefix
    def __lt__(self,other):
        c=self.bound.cmp(other.bound)
        if c:return c>0
        return (self.lex,self.depth,self.ticket)<(other.lex,other.depth,other.ticket)


def better(a,b):
    c=a[1].cmp(b[1]);return c>0 or (c==0 and a[0]<b[0])

def insert_rank(out,candidate,K=None):
    idx=0
    while idx<len(out) and not better(candidate,out[idx]):idx+=1
    out.insert(idx,candidate)
    if K is not None and len(out)>K:out.pop()

def sort_rank(items):
    out=[]
    for item in items:insert_rank(out,item)
    return out


def run(data):
    engine=OnlineMI(data['profiles'],data['k'],data.get('epsilon',0),
                    data.get('vertex_limit',6),data.get('group_size',4))
    winners,stats=engine.top(int(data['top']))
    result={'top':[{'word':list(w),'scores':list(map(str,engine.word_scores(w))),
                    'entropy_expression':repr(v)} for w,v in winners],
            'statistics':stats.__dict__, 'universe':engine.sigma**engine.k,
            'comparison':'exact rational logarithm sign; no floating-point rankings'}
    if 'tuple_budget' in data:
        selected,spent,bstats=engine.tuple_budget_prefix(int(data['tuple_budget']))
        result['tuple_budget']={'spent':spent, 'words':[list(w) for w,v in selected],
                                'statistics':bstats.__dict__}
    return result

if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('usage: online_mi.py INPUT.json')
    print(json.dumps(run(json.load(open(sys.argv[1]))),indent=2))
