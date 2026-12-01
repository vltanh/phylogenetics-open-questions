#!/usr/bin/env python3
"""Independent exact checks: leaf-insertion graphs and full Gibbs products.
This oracle does not use the psi recurrence or reroot ratios.
"""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb
from itertools import combinations
from pathlib import Path
import json
from root_posterior import root_posterior, validate, psi_values

BETAS = tuple(map(Q, ['-7/4','-3/2','-5/4','-1','0','2']))


def weight(beta, n):
    b = beta + 2
    ans = Q(1)
    for k in range(n-1): ans *= b + k
    return ans


def normalizers(beta, n):
    ws = [weight(beta, k) for k in range(n+1)]
    zs = [Q(0)]*(n+1)
    for k in range(2,n+1):
        zs[k] = sum((comb(k-1,i-1)*ws[i]*ws[k-i] for i in range(1,k)),Q(0))
    return ws,zs


def all_graphs(n):
    assert n >= 3
    graphs = [(('0','i1'),('1','i1'),('2','i1'))]
    for label in range(3,n):
        new = []
        for g in graphs:
            for pos,(a,b) in enumerate(g):
                v = 'i'+str(label-1)
                new.append(g[:pos]+g[pos+1:]+((a,v),(b,v),(str(label),v)))
        graphs=new
    return graphs


def root_mass(edges, root, beta):
    graph=defaultdict(list)
    for a,b in edges: graph[a].append(b);graph[b].append(a)
    n=sum(len(ns)==1 for ns in graph.values())
    ws,zs=normalizers(beta,n)
    def part(v,parent):
        children=[x for x in graph[v] if x!=parent]
        if not children: return 1,Q(1)
        assert len(children)==2
        (nl,ml),(nr,mr)=(part(x,v) for x in children)
        return nl+nr,ws[nl]*ws[nr]/zs[nl+nr]*ml*mr
    a,b=root
    (na,ma),(nb,mb)=part(a,b),part(b,a)
    return ws[na]*ws[nb]/zs[n]*ma*mb


def success_formula(beta,n):
    """Diagnostic finite formula for the central regime, with uniform MAP ties."""
    ws,zs=normalizers(beta,n)
    def q(k,i):return Q(comb(k,i))*ws[i]*ws[k-i]/(2*zs[k])
    ans=Q(0)
    for i in range(1,n):
        if 2*i==n:
            ans+=q(n,i)
        elif 2*i<n:
            large=n-i
            for j in range(1,large):
                if max(j,large-j)<=i:
                    ties=1+int(j==i)+int(large-j==i)
                    ans+=2*q(n,i)*q(large,j)/ties
    return ans


def verify():
    checked_graphs=0; checked_roots=0; checked_normalizers=0
    success_rows=[]
    for beta in BETAS:
        ws,zs=normalizers(beta,80)
        ps=psi_values(beta,80)
        for n in range(2,81):
            assert ps[n]==ws[n]/zs[n]
            checked_normalizers+=1
    for n in range(3,8):
        graphs=all_graphs(n)
        counts={beta:Q(0) for beta in BETAS}
        totals={beta:Q(0) for beta in BETAS}
        for graph in graphs:
            _,sides,_=validate(graph)
            balance={tuple(sorted(e)):min(sides[e],n-sides[e]) for e in graph}
            most_balanced={e for e,b in balance.items() if b==max(balance.values())}
            for beta in BETAS:
                out=root_posterior(graph,beta,Q(9,10))
                oracle={tuple(sorted(e)):root_mass(graph,e,beta) for e in graph}
                total=sum(oracle.values(),Q(0))
                exact={e:p/total for e,p in oracle.items()}
                assert out['posterior']==exact
                assert out['relative_score_updates']==2*n-4
                assert sum(exact.values(),Q(0))==1
                assert out['optimal_conditional_exact_success']==max(exact.values())
                if beta > -Q(3,2):
                    assert set(out['map_edges'])==most_balanced
                elif beta == -Q(3,2):
                    assert set(exact.values())=={Q(1,2*n-3)}
                else:
                    assert all(balance[e]==1 for e in out['map_edges'])
                selected=out['coverage_set']
                assert sum(exact[e] for e in selected)>=Q(9,10)
                assert sum(sorted(exact.values(),reverse=True)[:len(selected)-1])<Q(9,10)
                counts[beta]+=max(oracle.values())
                totals[beta]+=total
                checked_graphs+=1;checked_roots+=len(graph)
        for beta in BETAS:
            assert totals[beta]==1
            if beta>=-Q(3,2):assert counts[beta]==success_formula(beta,n)
            success_rows.append({'n':n,'beta':str(beta),'optimal_unconditional_exact_success':str(counts[beta])})
    # Malformed inputs are rejected; the two-leaf edge is supported.
    assert root_posterior([['a','b']],Q(-1))['optimal_conditional_exact_success']==1
    invalid=[[],[['a','a']],[['a','b'],['a','b']],[['a','b'],['b','c']],
             [['a','b'],['c','d']]]
    for x in invalid:
        try:root_posterior(x)
        except (ValueError,TypeError):pass
        else:raise AssertionError(('accepted invalid graph',x))
    result={
        'status':'passed','arithmetic':'exact fractions',
        'independent_oracle':'full normalized Gibbs likelihood at every edge; unrooted graphs by leaf insertion',
        'graph_parameter_pairs':checked_graphs,'root_likelihood_comparisons':checked_roots,
        'normalizer_ratio_checks':checked_normalizers,'max_n_exhaustive':7,
        'parameters':[str(b) for b in BETAS],
        'optional_accuracy_formula_checked':True,
        'success_rows':success_rows,
        'lean_compiled':False,
    }
    Path(__file__).with_name('verification.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='success_rows'},indent=2))

if __name__=='__main__':verify()
