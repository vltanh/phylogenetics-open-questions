"""Integer-only elimination certificate for the three-leaf theorem."""
from itertools import permutations,product


MULTIPLE=((12,14,26),(12,18,20,30),(8,20,22,30))
UNIQUE=((21,51,65),(32,38,42,68),(25,47,55,57))


def solutions(rows=MULTIPLE,nonnegative=False):
    xy,xz,yz=rows
    for y,(s,d) in product(permutations(xz),permutations(yz,2)):
        i,j,k,f=y
        if tuple(sorted((s,d,s-j+f,d-i+k)))!=yz:
            continue
        for u,v,t in permutations(xy):
            twice=(-u+v+j-f-s+d,-i+j-s+d,-u+v+j-k,-v+t-j+f,-v+t-i+k,
                   -i-j+k+f,u+i-d,u-j+s,-t+i+s)
            if min(twice)>0 or nonnegative and min(twice)==0:
                yield twice

if __name__=='__main__':
    certified=set(solutions())
    expected={(4,10,2,13,3,2,2,2,1),(6,10,4,12,2,2,1,1,1)}
    assert certified=={tuple(2*a for a in v) for v in expected}
    print('The only positive vectors are',sorted(expected))
    unique=(16,14,18,22,2,10,3,4,1)
    assert set(solutions(UNIQUE,True))=={tuple(2*t for t in unique)}
    assert set(solutions(MULTIPLE,True))==certified
    def observations(weights):
        l,m,r,a,b,c,p,q,h=weights
        cells=((p+q+m,p+q+l+c+r,p+q+l+a+b+r),
               (p+h+l+a,p+h+m+r+b,p+h+l+c+b,p+h+m+r+c+a),
               (q+h+r+b,q+h+m+l+a,q+h+r+c+a,q+h+m+l+c+b))
        return tuple(tuple(sorted(cell)) for cell in cells)
    for center,goal in [(unique,1),((4,10,2,13,3,2,2,2,1),2)]:
        for signs in product((-1,1),repeat=9):
            scaled=tuple(100*a+s for a,s in zip(center,signs))
            candidates=set(solutions(observations(scaled),True))
            assert len(candidates)==goal and len({sum(c) for c in candidates})==1
    print('The nonnegative fibres on both centres and 1,024 rational cube corners have the predicted sizes and costs.')
