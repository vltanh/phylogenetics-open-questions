"""Compare the pair and triple certificates to actual unrestricted four-way distances."""
from itertools import combinations
from fractions import Fraction as F
from pair_bounds import bounds,profile,optimum,packing

def run():
    words=('0','1','00','01')
    budget=optimum(words)
    cap,_=bounds(words,(0,2),budget)
    assert budget==8 and cap==1
    words=('0','1','01','010'); pair=(0,3)
    budget=optimum(words); cap,lb=bounds(words,pair,budget)
    actual=profile(words,*pair)
    assert budget==9 and actual[0,1]==10 and lb[0,1]==10
    assert profile((words[0],words[3]),0,1)[0,1]==optimum((words[0],words[3]))==2
    k=0
    for words in combinations(('', '0','1','00','01','10','11'),4):
        total=optimum(words)
        for pair in combinations(range(4),2):
            cap,lb=bounds(words,pair,total)
            direct=profile(words,*pair)
            target=profile(tuple(words[i] for i in pair),0,1)
            for c,v in direct.items():
                assert lb[c]<=v
                assert v!=total or cap>=target[c]
                assert lb[c]>total or target[c]<=cap
                k+=1
    words=('0','1','01','100')
    tri=list(combinations(range(4),3)); pair=list(combinations(range(4),2))
    edges=[set(combinations(t,2)) for t in tri]
    pair_min={e:optimum(tuple(words[i] for i in e)) for e in pair}
    gains=[optimum(tuple(words[i] for i in t))-sum(pair_min[e] for e in h) for t,h in zip(tri,edges)]
    assert gains==[1,1,0,1] and packing(pair,edges,gains)==F(3,2)
    assert packing([0,1,2],[{0,1},{1,2},{2,0}],[1,1,1])==F(3,2)
    print(k,'conditioned four-way cell comparisons, two strict examples and a fractional optimum passed.')
if __name__=='__main__':
    run()
