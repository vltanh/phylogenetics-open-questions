"""Independent enumeration for the uniform-scoring witness, plus DP comparison."""
from itertools import combinations
import json
import independent as check
from recurrence import run as recurrence_run


def run():
    check.WORDS=['CCBCAB','CCBABC','ACABBB','ABCA']
    # Three coordinates suffice for this witness: match, mismatch, gap.
    check.PARAM=(11,1,0,0,0,0,14)
    check.path_count=0
    check.radii.clear()
    def feature(a,b):
        v=[0]*7
        if a!='-' and b!='-':v[0 if a==b else 1]=1
        return v
    check.symbol_feature=feature
    initial={}
    for i,j in combinations(range(4),2):
        _,initial[i,j]=check.align([check.WORDS[i]],[check.WORDS[j]],strict=False)
    T0=(((0,1),2),3)
    U=((0,1),(2,3))
    V=(((0,1),3),2)
    assert check.cluster(initial)==T0
    assert [check.dot(initial[p],check.PARAM) for p in combinations(range(4),2)]==[41,34,34,35,33,24]
    expected_rows_U=['CCBCAB--','CCB-ABC-','--ACABBB','----ABCA']
    expected_rows_V=['CCBCAB--','CCB-ABC-','--ACABBB','-ABCA---']
    states=[]
    for T,expected,expected_rows,expected_sp in [(T0,U,expected_rows_V,151),(U,V,expected_rows_U,164),(V,U,expected_rows_V,151)]:
        rows,ids=check.progressive(T)
        rows=[rows[ids.index(i)] for i in range(4)]
        assert rows==expected_rows
        feats={(i,j):check.pair_feature(rows[i],rows[j]) for i,j in combinations(range(4),2)}
        assert check.cluster(feats)==expected
        score=sum(check.dot(f,check.PARAM) for f in feats.values())
        assert score==expected_sp
        states.append({'tree':T,'next':expected,'rows':rows,'SP':score})
    period,trace,transient=recurrence_run(check.WORDS,14,lambda a,b:11 if a==b else 1)
    assert (period,transient)==(2,1)
    assert [T for T,A,S in trace]==[T0,U,V]
    return {'paths_enumerated':check.path_count,'strict_comparisons':len(check.radii),
            'recurrence_period':period,'recurrence_transient':transient,'states':states}

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
