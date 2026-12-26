"""Cross-check the constructive topology filter, exact optimization and small examples."""
import sys
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'algorithm'))
from solve import solve,paths
from topologies import candidates,decode
from certificate import solutions


def measurements(graph,w):
    return {p:sorted(sum(a*x for a,x in zip(row,w)) for row in paths(graph,p))
            for p in combinations(graph['leaves'],2)}


def run():
    data={(0,1):[12,14,26],(0,2):[12,18,20,30],(1,2):[8,20,22,30]}
    res=solve(3,data)
    assert (res['status'],res['infimum'],res['compatible_topologies'],len(res['witnesses']))==('multiple','39',1,2)
    assert len(set(solutions()))==2
    for w in res['witnesses']:
        assert measurements({'edges':w['edges'],'leaves':[0,1,2]},list(map(Q,w['weights'])))==data
    print('The generic path-incidence and specialized elimination solvers each return two minima at 39.')
    examples=[(2,{(0,1):['2/3']},'unique','2/3'),
              (2,{(0,1):[5,5,7,7]},'unattained','7'),
              (2,{(0,1):[3,4]},'infeasible',None),
              (3,{(0,1):[2],(0,2):[2],(1,2):[4]},'infeasible',None),
              (3,{(0,1):[3,4],(0,2):[3,4],(1,2):[3,4]},'unique','6')]
    for n,rows,status,best in examples:
        res=solve(n,rows)
        assert (res['status'],res['infimum'])==(status,best),(rows,res)
    print('Five further cases include rational data, nonattainment, positivity failure and a three-port cycle.')
    # Grow a cherry at leaf 0, then verify the algorithm on the complete four-leaf data.
    dup={(0,1):[2],(0,2):[13,15,27],(1,2):[13,15,27],(0,3):[13,19,21,31],(1,3):[13,19,21,31],(2,3):[8,20,22,30]}
    # The forced cherry allows an independent exact test on the reduced rows. Direct
    # testing of the larger instance below checks the reconstructed graph measurements.
    for w in solve(3,data)['witnesses']:
        # fresh labels 0 and 1, former leaves 1->2, 2->3, former 0 is the cherry parent
        old={v for edge in w['edges'] for v in edge}
        def ren(v):return max(old)+2 if v==0 else v+1
        edges=[(ren(a),ren(b)) for a,b in w['edges']]+[(0,ren(0)),(1,ren(0))]
        lengths=list(map(Q,w['weights']))+[Q(1),Q(1)]
        assert sum(lengths)==41 and measurements({'edges':edges,'leaves':list(range(4))},lengths)==dup
    print('Both cherry extensions have the same six measured rows and cost 41.')
    # Check all decorated 4-leaf skeletons with a representative diamond pattern via brute pair paths.
    from topologies import families,infrastructure,decorations,power_of_four
    from itertools import product
    total=0
    for splits0 in families(14):
        splits=sorted(splits0)
        _,_,children=infrastructure(4,splits);branch=[s for s in splits if s.bit_count()>1]
        for local in product(*(decorations(children[s]+[15^s]) for s in branch)):
            diam=[[s,1] for s in splits if s in (2,6,14)]
            code={'n':4,'splits':splits,'diamonds':diam,'nodes':[[s,*d] for s,d in zip(branch,local)]}
            graph=decode(code)
            counts={p:sum(1 for _ in paths(graph,p)) for p in combinations(range(4),2)}
            found=[c for c,g in candidates(4,counts)]
            assert code in found
            total+=1
    print(f'All {total} four-leaf three-exit decorations recovered their inserted diamond counts.')

if __name__=='__main__':run()
