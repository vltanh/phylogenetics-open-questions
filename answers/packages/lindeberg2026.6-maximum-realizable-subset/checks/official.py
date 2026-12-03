"""Cross-check the encoding against pinned RealLCA helper_functions on PYTHONPATH."""
from collections import defaultdict
from itertools import product
from helper_functions import X1, X2_resp_Y2, get_R_plus
from verify import encoding, subsets, order

if __name__=='__main__':
    count=0
    for k in range(1,4):
        guards,arcs=encoding(k)
        for subset in subsets(guards+arcs):
            rows=defaultdict(set)
            for _,_,p,q,_,_ in subset:
                rows[p].add(q)
            closure=get_R_plus(dict(rows),set(range(1+3*k)))
            official=X1(closure)[0] and X2_resp_Y2(dict(rows),closure)[0]
            tokens=list(product(range(k),range(2)))
            split=order(tokens,[(i,j) for i,j,*_ in subset]) is not None
            assert official==split,(k,subset,official)
            count+=1
    print(count,'guard/arc subsets agreed with RealLCA')
