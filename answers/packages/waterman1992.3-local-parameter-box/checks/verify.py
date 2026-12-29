from fractions import Fraction as F
from itertools import product
from random import Random
from envelope import (certify, certify_octant, face_points, value, traceback,
                      box_constraints, signed_chart, SIMPLEX)


def paths(x,y,matrix):
    # Exhaust all starting grid points and all monotone paths, with exact labels.
    def visit(i,j,last,plane,start,trace):
        yield ((start,trace),plane)
        base,q,r,s=plane
        if i<len(x) and j<len(y):
            yield from visit(i+1,j+1,0,(base+matrix[x[i],y[j]],q-1,r,s),start,trace+(0,))
        if i<len(x):
            yield from visit(i+1,j,1,(base,q,r-(last!=1),s-1),start,trace+(1,))
        if j<len(y):
            yield from visit(i,j+1,2,(base,q,r-(last!=2),s-1),start,trace+(2,))
    return dict(item for i in range(len(x)+1) for j in range(len(y)+1)
                for item in visit(i,j,0,(0,0,0,0),(i,j),()))


def decoded(ends,backs):
    def decode(n):
        for old in backs[n]:
            if old is None:
                yield ((n[0],n[1]),())
            else:
                for start,trace in decode(old):
                    yield (start,trace+(n[2],))
    return {p for end in ends for p in decode(end)}


def check():
    matrix={(a,b):4 if a==b else -2 for a,b in product('AB',repeat=2)}
    box=((0,5),(0,3),(0,2))
    cases=[('',''),('AB',''),('A','B'),('AA','A'),('ABA','AAB'),('ABBA','ABA')]
    face_count=0
    for x,y in cases:
        brute=paths(x,y,matrix)
        cells,calls=certify(x,y,matrix,box)
        graph_vertices=set().union(*cells.values())
        assert calls<=len(cells)+len(graph_vertices)
        # Every feasible affine path plane lies below each certified cell at all
        # its vertices, hence throughout every cell.
        for p in graph_vertices:
            assert max(value(s,p) for s in cells)==max(value(s,p) for s in set(brute.values()))
        for face,p in face_points(cells,box_constraints(box)).items():
            val,ends,backs=traceback(x,y,matrix,p)
            expected={key for key,s in brute.items() if value(s,p)==val}
            assert decoded(ends,backs)==expected
            if len(face)>1:
                # Push every interior test point halfway towards a vertex.
                q=tuple((a+b)/2 for a,b in zip(p,min(face)))
                v,e,b=traceback(x,y,matrix,q)
                assert decoded(e,b)==expected
            face_count+=1
    charts=0
    for signs in product((-1,1),repeat=3):
        x,y='ABA','BAB'
        cells,calls=certify_octant(x,y,matrix,signs)
        brute={signed_chart(s,signs) for s in paths(x,y,matrix).values()}
        vs=set().union(*cells.values())
        assert calls<=len(cells)+len(vs)
        for q in vs:
            assert max(value(s,q) for s in cells)==max(value(s,q) for s in brute)
        for q in face_points(cells,SIMPLEX).values():
            t=1-sum(q)
            if t:
                p=tuple(si*zi/t for si,zi in zip(signs,q))
                assert max(value(s,q) for s in cells)==t*traceback(x,y,matrix,p)[0]
        charts+=1
    print(f'{charts} complete unbounded signed octants checked including simplex vertices at infinity.')
    rng=Random(199203)
    x=''.join(rng.choice('ABCD') for _ in range(35))
    y=x[:8]+'CD'+x[8:17]+'AA'+x[19:25]+'BC'+x[29:]
    matrix={(a,b):5 if a==b else -3 for a,b in product('ABCD',repeat=2)}
    model=((0,4),(1,5),(1,3))
    cells,calls=certify(x,y,matrix,model)
    v=set().union(*cells.values())
    print(f'{len(cases)} exact path instances and {face_count} faces, all traceback paths agreed.')
    print(f'Illustration {len(x)} x {len(y)}: {len(cells)} robust planes, {len(v)} graph vertices, {calls} oracle calls.')
    for q in [(F(a,2),F(b,2),F(c,2)) for a in range(0,9,2)
              for b in range(2,11,2) for c in range(2,7,2)]:
        assert max(value(s,q) for s in cells)==traceback(x,y,matrix,q)[0]
    print('75 extra parameter choices agreed with independent scalar traceback.')
if __name__=='__main__':
    check()
