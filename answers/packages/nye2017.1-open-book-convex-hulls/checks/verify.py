"""Exact checks independent of the Lean source."""
from fractions import Fraction as F
from random import Random
from solver import (Point, add, mul, crossing, page_generators,
                    spine_generators, affine_rank, project_book, verify_certificate)


def main():
    rng = Random(20261129)
    counts = {"mixture_crossings":0,"three_crossing_recovery":0,
              "rank_configurations":0,"projection_instances":0,
              "certificates":0,"corrupted_rejected":0}
    for d in range(7):
        for trial in range(40):
            P = [Point(0,tuple(rng.randint(-5,5) for _ in range(d)),rng.randint(1,6)) for _ in range(3)]
            Q = [Point(1,tuple(rng.randint(-5,5) for _ in range(d)),rng.randint(1,6)) for _ in range(4)]
            Z = [tuple(F(rng.randint(-5,5)) for _ in range(d)) for _ in range(2)]
            a,b = [F(rng.randint(1,8)) for _ in range(5)],[F(rng.randint(1,8)) for _ in range(6)]
            a,b = [v/sum(a) for v in a],[v/sum(b) for v in b]
            px = tuple(sum(a[i]*P[i].x[t] for i in range(3)) + sum(a[3+i]*Z[i][t] for i in range(2)) for t in range(d))
            qx = tuple(sum(b[i]*Q[i].x[t] for i in range(4)) + sum(b[4+i]*Z[i][t] for i in range(2)) for t in range(d))
            R,S = sum(a[i]*P[i].r for i in range(3)),sum(b[i]*Q[i].r for i in range(4))
            reconstructed = tuple(sum(a[i]*b[j]*(P[i].r+Q[j].r)/(R+S)*crossing(P[i],Q[j])[t]
                                      for i in range(3) for j in range(4)) +
                                  sum((S*a[3+i]+R*b[4+i])/(R+S)*Z[i][t] for i in range(2)) for t in range(d))
            coeffsum = sum(a[i]*b[j]*(P[i].r+Q[j].r)/(R+S) for i in range(3) for j in range(4))
            coeffsum += sum((S*a[3+i]+R*b[4+i])/(R+S) for i in range(2))
            assert reconstructed == crossing(Point(0,px,R),Point(1,qx,S)) and coeffsum == 1
            counts["mixture_crossings"] += 1
    for n in range(3,13):
        for trial in range(10):
            d = n-1
            X = [tuple(F(1+(i == t+1)) for t in range(d)) for i in range(n)]
            P = [Point(min(i,2),X[i],rng.randint(1,9)) for i in range(n)]
            G,V = spine_generators(P),page_generators(P,range(5))
            assert affine_rank(G) == n-1
            for page in (0,1,2):
                assert affine_rank(V[page]) == n
            assert affine_rank(V[3]) == n-1
            counts["rank_configurations"] += 1
            p,q,r = P[:3]
            aa,bb = (p.r+q.r)/(2*q.r),(p.r+r.r)/(2*r.r)
            recovered = add(mul(aa,crossing(p,q)),add(mul(bb,crossing(p,r)),mul(1-aa-bb,crossing(q,r))))
            assert recovered == p.x
            counts["three_crossing_recovery"] += 1
    # Sharpness in all dimension/sample-size regimes, including a point spine.
    for d in range(8):
        for n in range(3,13):
            rank = min(d,n-1)
            X = [tuple(F(1+(i == t+1 and i <= rank)) for t in range(d)) for i in range(n)]
            P = [Point(min(i,2),X[i],1+i % 5) for i in range(n)]
            G,V = spine_generators(P),page_generators(P,range(5))
            assert affine_rank(X) == rank and affine_rank(G) == rank
            assert all(affine_rank(V[j]) == rank+1 for j in (0,1,2))
            assert affine_rank(V[3]) == rank
            counts["rank_configurations"] += 1
    P = [Point(0,(0,0),1),Point(1,(2,0),1),Point(2,(0,2),1)]
    out = project_book(P,range(4),Point(0,(0,0),0))
    assert out["point"] == (F(1,3),)*3 and out["squared_distance"] == F(1,3)
    fixtures = [([],range(3),Point(0,(),0)),
                ([Point(0,(),2)],range(3),Point(2,(),1)),
                ([Point(0,(1,2),0)],range(3),Point(2,(0,0),1)),
                ([Point(0,(0,),1),Point(1,(2,),1)],range(4),Point(3,(0,),1))]
    for _ in range(28):
        d,m = rng.randint(0,2),rng.randint(1,4)
        points = [Point(rng.randrange(3),tuple(rng.randint(-2,2) for _ in range(d)),rng.randint(0,3)) for _ in range(m)]
        fixtures.append((points,range(4),Point(rng.randrange(4),tuple(rng.randint(-3,3) for _ in range(d)),rng.randint(0,3))))
    fixtures.append((P,range(4),Point(0,(0,0),0)))
    for points,pages,target in fixtures:
        answer = project_book(points,pages,target)
        counts["projection_instances"] += 1
        if not points:
            assert answer is None
            continue
        V = page_generators(points,pages)
        for j,c in answer["page_certificates"].items():
            z = target.x+(target.r if j == target.page else -target.r,)
            assert verify_certificate(V[j],z,c)
            assert answer["squared_distance"] <= c["squared_distance"]
            bad = dict(c,weights=list(c["weights"]))
            bad["weights"][0] += 1
            assert not verify_certificate(V[j],z,bad)
            bad_cost = dict(c,squared_distance=c["squared_distance"]+1)
            assert not verify_certificate(V[j],z,bad_cost)
            counts["certificates"] += 1
            counts["corrupted_rejected"] += 2
    print(counts)


if __name__ == "__main__":
    main()
