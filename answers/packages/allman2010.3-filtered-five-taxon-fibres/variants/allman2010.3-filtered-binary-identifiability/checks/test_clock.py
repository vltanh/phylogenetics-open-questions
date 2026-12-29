"""Exercise the clock inverse with rational reference probabilities and path products."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from infer_parameters import PAIRS, infer, clock_inverse
from test_inference import observations


def raw_patterns(point, data):
    # Use separate high precision arithmetic for the square roots, then sum hidden states.
    with localcontext() as ctx:
        ctx.prec = 85
        def fide(key):
            f = Q(point["fidelity_squares"][key])
            assert 0 < f < 1
            return (D(f.numerator)/D(f.denominator)).sqrt()
        a,b,c,d,e,u,v = map(fide, "abcdeuv")
        def p(x,i,j):
            return (1+(x if i == j else -x))/2
        masses = {}
        for pair in PAIRS:
            i,j,k,l,m = [str(n) in pair for n in range(1,6)]
            masses[pair] = sum(p(a,g,i)*p(b,g,j)*p(c,h,k)*p(d,f,l)*p(e,f,m)*
                               p(u,g,h)*p(v,h,f) for f,g,h in product([0,1],repeat=3))/2
        total = sum(Q(data[k]) for k in PAIRS)
        for key, mass in masses.items():
            f = Q(data[key])/total
            assert abs(mass/sum(masses.values()) - D(f.numerator)/D(f.denominator)) < D("1e-75")


def check(data, edge, point):
    raw_patterns(point, data)
    f = {k: Q(v) for k,v in point["fidelity_squares"].items()}
    a,b,c,d,e,u,v = (f[k] for k in "abcdeuv")
    paths = {"u": ([a,b],[c,d*v,e*v]), "v": ([d,e],[c,a*u,b*u]),
             "c": ([1],[a*u,b*u,d*v,e*v]),
             "a": ([1],[b,c*u,d*v*u,e*v*u]), "b": ([1],[a,c*u,d*v*u,e*v*u]),
             "d": ([1],[e,c*v,a*u*v,b*u*v]), "e": ([1],[d,c*v,a*u*v,b*u*v])}
    left,right = paths[edge]
    assert min(left) == max(left) and min(right) == max(right)
    assert f[edge]*left[0] < right[0] and f[edge]*right[0] < left[0]


def finite(data, expected):
    ans = clock_inverse(infer(data))
    assert ans["kind"] == ("finite" if expected else "empty")
    points = ans["points"]
    assert sorted(p["root_edge"] for p in points) == sorted(expected), ans
    for p in points:
        check(data, p["root_edge"], p)
    return points


if __name__ == "__main__":
    folder = Path(__file__).parent
    data = json.loads((folder/"clock_two.json").read_text())
    assert [p["parameter"] for p in finite(data,"uc")] == ["9","23"]
    finite(dict(zip(PAIRS,[16,7,1,1,7,1,1,2,2,36])),"vc")
    data = json.loads((folder/"clock_ray.json").read_text())
    ray = clock_inverse(infer(data))
    assert ray["kind"] == "open_ray" and Q(ray["lower"]) == Q(5,2)
    for z in [Q(2500001,1000000), Q(3), Q(12), Q(10**8)]:
        check(data,"c",infer(data,z)["evaluated_point"])
    for a in [Q(1,2),Q(4,5)]:
        for d in [Q(3,7),Q(3,4)]:
            u,v = Q(2,5), Q(3,5)
            c = a*u
            h = c*v
            for edge,edges in [("d",(a,a,c,h/2,h,u,v)),("e",(a,a,c,h,h/2,u,v))]:
                finite(observations(edges),edge)
            c = d*v
            h = c*u
            for edge,edges in [("a",(h/2,h,c,d,d,u,v)),("b",(h,h/2,c,d,d,u,v))]:
                finite(observations(edges),edge)
    data = observations([Q(1,2)]*7)
    ray = clock_inverse(infer(data))
    assert ray["kind"] == "open_ray"
    check(data,"c",ray["witness_point"])
    assert Q(ray["lower"]) > Q(5,3)
    finite(dict.fromkeys(PAIRS,1),"")
    finite(observations([Q(2,3),Q(2,3),Q(1,3),Q(1,2),Q(1,2),Q(1,2),Q(2,3)]),"")
    print("Clock roots, ray, path products and direct hidden-state probabilities verified.")
