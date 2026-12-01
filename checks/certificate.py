"""Integer-only elimination certificate for the three-leaf theorem."""
from itertools import permutations,product


def solutions():
    xy=(12,14,26);xz=(12,18,20,30);yz=(8,20,22,30)
    for y,(s,d) in product(permutations(xz),permutations(yz,2)):
        i,j,k,f=y
        if tuple(sorted((s,d,s-j+f,d-i+k)))!=yz:
            continue
        for u,v,t in permutations(xy):
            twice=(-u+v+j-f-s+d,-i+j-s+d,-u+v+j-k,-v+t-j+f,-v+t-i+k,
                   -i-j+k+f,u+i-d,u-j+s,-t+i+s)
            if min(twice)>0:
                yield twice

if __name__=='__main__':
    certified=set(solutions())
    expected={(4,10,2,13,3,2,2,2,1),(6,10,4,12,2,2,1,1,1)}
    assert certified=={tuple(2*a for a in v) for v in expected}
    print('The only positive vectors are',sorted(expected))
