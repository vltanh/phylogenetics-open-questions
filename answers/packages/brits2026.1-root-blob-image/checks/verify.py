#!/usr/bin/env python3
"""Independent exact checks. No Lean compilation and no floating point arithmetic.

The ordinary-state checker uses the literal rooted graph and Markov pruning;
it does not derive ordinary probabilities by substituting the effective edge.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import random

ROOT = Path(__file__).resolve().parents[1]
KEYS = ("rootU", "rootV", "uL", "vL", "uR", "vR", "outL", "outR")
H = ((1, 1, 1, 1), (1, 1, -1, -1),
     (1, -1, 1, -1), (1, -1, -1, 1))
PATTERNS = list(product(range(4), repeat=4))
EDGES = [("rho", "u", "rootU"), ("rho", "v", "rootV"),
         ("u", "hL", "uL"), ("v", "hL", "vL"),
         ("u", "hR", "uR"), ("v", "hR", "vR"),
         ("hL", "L", "outL"), ("hR", "R", "outR"),
         ("L", "a", "a"), ("L", "b", "b"),
         ("R", "c", "c"), ("R", "d", "d")]
POSTORDER = ("a", "b", "c", "d", "L", "R", "hL", "hR", "u", "v", "rho")


def kernel(e):
    x, y, z = e
    return ((1+x+y+z)/4, (1+x-y-z)/4,
            (1-x+y-z)/4, (1-x-y+z)/4)


def from_kernel(p):
    a, b, c, d = p
    return (a+b-c-d, a-b+c-d, a-b-c+d)


def admissible(e):
    return all(0 < x < 1 for x in e) and min(kernel(e)) >= 0


def strict(e):
    return admissible(e) and min(kernel(e)) > 0


def k2p(e):
    return e[0] == e[2]


def rate_compatible(e):
    return e[0]**2 <= e[1]


def mul(*es):
    out = [F(1)] * 3
    for e in es:
        out = [a*b for a, b in zip(out, e)]
    return tuple(out)


def blend(w, a, b):
    return tuple(w*x+(1-w)*y for x, y in zip(a, b))


def paths(n):
    return [mul(n["outL"], n["outR"], n["uL"], n["uR"]),
            mul(n["outL"], n["outR"], n["uL"], n["rootU"], n["rootV"], n["vR"]),
            mul(n["outL"], n["outR"], n["vL"], n["rootV"], n["rootU"], n["uR"]),
            mul(n["outL"], n["outR"], n["vL"], n["vR"])]


def effective(n):
    uu, uv, vu, vv = paths(n)
    return blend(n["p"], blend(n["q"], uu, uv), blend(n["q"], vu, vv))


def lift(e, continuous=False):
    x, y, z = e
    m = min(1-x, 1-y, 1-z, 1+x-y-z, 1-x+y-z, 1-x-y+z)
    if continuous:
        m = min(m, 1-x*x/y)
    assert m > 0
    t = 1-m/8
    c = (t**3+t**5)/2
    n = {key: (t, t, t) for key in KEYS}
    n["outL"] = tuple(x/c for x in e)
    n["p"] = n["q"] = F(1, 2)
    return n


def eval_channel(e, s):
    return F(1) if s == 0 else e[s-1]


def quartet(pendants, e, g):
    i, j, k, l = g
    if i ^ j ^ k ^ l:
        return F(0)
    q = eval_channel(e, i ^ j)
    for a, s in zip(pendants, g):
        q *= eval_channel(a, s)
    return q


def network_fourier(pendants, n, g):
    uu, uv, vu, vv = paths(n)
    p, q = n["p"], n["q"]
    return (p*q*quartet(pendants, uu, g)
            + p*(1-q)*quartet(pendants, uv, g)
            + (1-p)*q*quartet(pendants, vu, g)
            + (1-p)*(1-q)*quartet(pendants, vv, g))


def retained_graph(n, pendants, left, right):
    params = dict(n)
    params.update(zip("abcd", pendants))
    children = {v: [] for v in POSTORDER}
    for src, dst, name in EDGES:
        if dst == "hL" and src != left:
            continue
        if dst == "hR" and src != right:
            continue
        children[src].append((dst, kernel(params[name])))
    return children


def prune(children, pattern, postorder=POSTORDER, root="rho"):
    likelihood = {}
    observed = dict(zip("abcd", pattern))
    for v in postorder:
        if v in observed:
            likelihood[v] = [F(int(s == observed[v])) for s in range(4)]
            continue
        row = []
        for s in range(4):
            value = F(1)
            for child, transition in children[v]:
                value *= sum(transition[s ^ t]*likelihood[child][t] for t in range(4))
            row.append(value)
        likelihood[v] = row
    return sum(likelihood[root])/4


def ordinary_network(n, pendants):
    p, q = n["p"], n["q"]
    scenarios = [("u", "u", p*q), ("u", "v", p*(1-q)),
                 ("v", "u", (1-p)*q), ("v", "v", (1-p)*(1-q))]
    laws = []
    for left, right, weight in scenarios:
        graph = retained_graph(n, pendants, left, right)
        laws.append((weight, [prune(graph, s) for s in PATTERNS]))
    return [sum(weight*law[i] for weight, law in laws) for i in range(256)]


def ordinary_semidirected_network(n, pendants):
    """Root at vertex U; UV is one actual channel, without a split assumption."""
    p, q = n["p"], n["q"]
    scenarios = [("u", "u", p*q), ("u", "v", p*(1-q)),
                 ("v", "u", (1-p)*q), ("v", "v", (1-p)*(1-q))]
    order = tuple(v for v in POSTORDER if v not in ("rho", "u", "v"))+("v", "u")
    params = dict(n)
    params.update(zip("abcd", pendants))
    laws = []
    for left, right, weight in scenarios:
        graph = {v: [] for v in order}
        graph["u"].append(("v", kernel(mul(n["rootU"], n["rootV"]))))
        for src, dst, name in EDGES:
            if src == "rho" or (dst == "hL" and src != left) or (dst == "hR" and src != right):
                continue
            graph[src].append((dst, kernel(params[name])))
        laws.append((weight, [prune(graph, s, order, "u") for s in PATTERNS]))
    return [sum(weight*law[i] for weight, law in laws) for i in range(256)]


def ordinary_quartet(e, pendants):
    graph = {v: [] for v in ("a", "b", "c", "d", "L", "R")}
    graph["L"] = [("a", kernel(pendants[0])), ("b", kernel(pendants[1])), ("R", kernel(e))]
    graph["R"] = [("c", kernel(pendants[2])), ("d", kernel(pendants[3]))]
    return [prune(graph, s, ("a", "b", "c", "d", "R", "L"), "L") for s in PATTERNS]


def transform(law):
    result = []
    for g in PATTERNS:
        acc = F(0)
        for p, s in zip(law, PATTERNS):
            sign = H[g[0]][s[0]]*H[g[1]][s[1]]*H[g[2]][s[2]]*H[g[3]][s[3]]
            acc += sign*p
        result.append(acc)
    return result


def random_channel(rng, allow_boundary=True):
    while True:
        qs = [rng.randrange(0 if allow_boundary else 1, 9) for _ in range(3)]
        if sum(q > 0 for q in qs) >= 2:
            row = [F(40, 40+sum(qs))]+[F(q, 40+sum(qs)) for q in qs]
            return from_kernel(row)


def random_ctmc(rng, interior=False):
    u = F(rng.randrange(1, 20), 20)
    w = F(rng.randrange(1 if interior else 0, 20), 20)
    v = u*u+(1-u*u)*w
    return (u, v, u)


def graph_checks():
    vertices = set(POSTORDER)
    indegree = {v: 0 for v in vertices}
    outdegree = {v: 0 for v in vertices}
    rank = {"rho": 0, "u": 1, "v": 1, "hL": 2, "hR": 2,
            "L": 3, "R": 3, "a": 4, "b": 4, "c": 4, "d": 4}
    for a, b, _ in EDGES:
        indegree[b] += 1
        outdegree[a] += 1
        assert rank[a] < rank[b]
    for v in vertices:
        assert (indegree[v], outdegree[v]) == (
            (0, 2) if v == "rho" else (1, 0) if v in "abcd" else
            (2, 1) if v in ("hL", "hR") else (1, 2))
    undirected = [("u", "v"), ("hL", "L"), ("hR", "R"),
                  ("L", "a"), ("L", "b"), ("R", "c"), ("R", "d")]
    directed = [("u", "hL"), ("v", "hL"), ("u", "hR"), ("v", "hR")]
    arcs = directed+undirected+[(b, a) for a, b in undirected]
    successful = []
    for edge in undirected:
        reached = set(edge)
        while True:
            nxt = reached | {b for a, b in arcs if a in reached}
            if nxt == reached:
                break
            reached = nxt
        if reached == vertices-{"rho"}:
            successful.append(edge)
    assert successful == [("u", "v")]
    core = {"u", "v", "hL", "hR"}
    assert {a for a, b in undirected+directed if a in core and b not in core} == {"hL", "hR"}
    assert len(undirected+directed) - (len(vertices)-1) + 1 == 2
    return {"rooted_vertices": len(vertices), "rooted_edges": len(EDGES),
            "undirected_root_positions_checked": len(undirected),
            "permitted_undirected_root_edge": successful[0],
            "reticulations": 2, "level": 2}


def k3_rates(e):
    x,y,z=e
    return x>=y*z and y>=x*z and z>=x*y


def k3_lift(e):
    n=lift(e)
    t=n["rootU"][0]
    c=(t**3+t**5)/2
    # Sort by coordinate value and restore the original character order at the end.
    order=sorted(range(3),key=e.__getitem__,reverse=True)
    x,y,z=(e[i]/c for i in order)
    u=(x+y)/(1+z)
    def restore(v):
        return tuple(v[order.index(i)] for i in range(3))
    n.update(uL=restore((u,u*z,z)),vL=restore((u*z,u,z)),
             outL=(t,t,t),p=(x-u*z)/(u-u*z))
    assert 0<n["p"]<1
    assert all(strict(n[k]) and k3_rates(n[k]) for k in KEYS)
    assert effective(n)==e
    return n


def check_exits():
    # The attachment vertices L,R each have a private leaf and a child
    # leading to a shared reticulation. The induced region has four crossing edges.
    inside={"u","v","hL","hR","L","R"}
    arcs=[("u","v"),("u","hL"),("u","hR"),("v","hL"),("v","hR"),
          ("hL","L"),("hR","R"),("L","a"),("R","b"),("L","x"),
          ("R","y"),("x","c"),("y","d"),("x","z"),("y","z"),("z","e")]
    crossing=[(a,b) for a,b in arcs if (a in inside)!=(b in inside)]
    assert {a for a,b in crossing}=={"L","R"}
    assert len({b for a,b in crossing})==len(crossing)==4
    for a,b in arcs:
        if not {a,b}<=inside:
            continue
        seen={a}
        while True:
            more=seen.union(*(set(e) for e in arcs if e!=(a,b) and seen.intersection(e)))
            if more==seen:
                break
            seen=more
        assert b in seen
    # Joint laws for a common amplifier, including exterior switches
    # that use just one of the sampled exit states.
    w=(F(1,3),F(2,3))
    lengths=(1,5)
    t=F(99,100)
    q=F(7,10)
    b=q/sum(x*t**k for x,k in zip(w,lengths))
    assert 0<b<1
    def joint(x,y,s):
        return (1+(3 if x==y else -1)*s)/16
    for x,y in product(range(4),repeat=2):
        assert sum(p*joint(x,y,b*t**k) for p,k in zip(w,lengths))==joint(x,y,q)
        assert sum(joint(x,r,q) for r in range(4))==F(1,4)


def verify():
    rng = random.Random(20261129)
    report = {"arithmetic": "fractions.Fraction only", "graph": graph_checks()}
    grid = []
    for b, c, d in product(range(8), repeat=3):
        if b+c+d <= 7:
            e = from_kernel((F(16-b-c-d, 16), F(b, 16), F(c, 16), F(d, 16)))
            if admissible(e):
                grid.append(e)
    for a, b in product(grid, repeat=2):
        assert strict(mul(a, b))
    report["channel_grid"] = len(grid)
    report["all_grid_products"] = len(grid)**2
    families = []
    for _ in range(60):
        families.append((random_channel(rng, False), False))
        families.append((random_ctmc(rng, True), True))
    for j in range(1, 20):
        families.append(((F(j, 20),)*3, False))
    for e, continuous in families:
        n = lift(e, continuous)
        assert all(admissible(n[k]) for k in KEYS)
        assert all(strict(n[k]) for k in KEYS)
        assert effective(n) == e
        if continuous:
            assert all(k2p(n[k]) and rate_compatible(n[k]) for k in KEYS)
        if k2p(e):
            assert all(k2p(n[k]) for k in KEYS)
    target=(F(2,5),F(2,5),F(1,10))
    assert strict(target) and not k3_rates(target)
    for e in [e for e in grid if strict(e)]+[e for e,_ in families]+[target]:
        k3_lift(e)
    n=k3_lift(target)
    pendants=[(F(1,2),)*3]*4
    law=ordinary_quartet(target,pendants)
    assert law==ordinary_network(n,pendants)==ordinary_semidirected_network(n,pendants)
    check_exits()
    report["k3_rate_lift"]={"outside_single_edge":list(map(str,target)),"pruning":"passed"}
    report["two_exit_marginals"]="passed"
    report["constructive_lifts"] = len(families)
    for e, _ in families:
        lengths = [rng.randrange(1, 21) for _ in range(rng.randrange(1, 10))]
        raw = [rng.randrange(1, 11) for _ in lengths]
        weights = [F(w, sum(raw)) for w in raw]
        x, y, z = e
        m = min(1-x, 1-y, 1-z, 1+x-y-z, 1-x+y-z, 1-x-y+z)
        t = 1-m/(2*(max(lengths)+1))
        c = sum(w*t**ell for w, ell in zip(weights, lengths))
        amplified = tuple(v/c for v in e)
        assert 0 < t < 1 and 1-m < c < 1
        assert strict(amplified)
        assert all(strict(mul(amplified, (t**ell,)*3)) for ell in lengths)
        assert tuple(sum(w*v*t**ell for w, ell in zip(weights, lengths))
                     for v in amplified) == e
        if k2p(e):
            assert k2p(amplified)
    report["generic_finite_path_lifts"] = len(families)
    nets = []
    for _ in range(120):
        for continuous in (False, True):
            n = {k: random_ctmc(rng) if continuous else random_channel(rng) for k in KEYS}
            n["p"] = F(rng.randrange(1, 10), 10)
            n["q"] = F(rng.randrange(1, 10), 10)
            e = effective(n)
            assert strict(e)
            uu, uv, vu, vv = paths(n)
            assert uv[0]*vu[0] == uu[0]*vv[0]*(n["rootU"][0]*n["rootV"][0])**2
            assert uv[0]*vu[0] < uu[0]*vv[0]
            if continuous:
                assert e[1] > e[0]**2
            pends = [random_channel(rng) for _ in range(4)]
            for g in PATTERNS:
                assert network_fourier(pends, n, g) == quartet(pends, e, g)
            for s in (1, 2, 3):
                q12 = quartet(pends, e, (s, s, 0, 0))
                q34 = quartet(pends, e, (0, 0, s, s))
                q13 = quartet(pends, e, (s, 0, s, 0))
                q24 = quartet(pends, e, (0, s, 0, s))
                assert q13*q24/(q12*q34) == e[s-1]**2
            if len(nets) < 4:
                nets.append((n, pends))
    report["rational_networks"] = 240
    report["network_fourier_coordinates"] = 240*256
    report["pairwise_inverse_checks"] = 240*3
    semis = []
    for j in range(81):
        continuous = j % 2 == 1
        n = {k: random_ctmc(rng) if continuous else random_channel(rng) for k in KEYS}
        if j == 0:
            n["rootU"] = (F(3, 5), F(1, 5), F(3, 5))
        n["rootV"] = (F(1),)*3  # A coordinate sentinel, not an actual semidirected edge.
        n["p"] = F(rng.randrange(1, 10), 10)
        n["q"] = F(rng.randrange(1, 10), 10)
        actual = [mul(n["rootU"], n["rootV"])]+[n[k] for k in KEYS[2:]]
        assert all(admissible(a) for a in actual)
        assert not admissible(n["rootV"])
        e = effective(n)
        assert strict(e)
        if continuous:
            assert all(rate_compatible(a) and k2p(a) for a in actual)
            assert e[1] > e[0]**2
        pends = [random_channel(rng) for _ in range(4)]
        for g in PATTERNS:
            assert network_fourier(pends, n, g) == quartet(pends, e, g)
        for s in (1, 2, 3):
            q12 = quartet(pends, e, (s, s, 0, 0))
            q34 = quartet(pends, e, (0, 0, s, s))
            q13 = quartet(pends, e, (s, 0, s, 0))
            q24 = quartet(pends, e, (0, s, 0, s))
            assert q13*q24/(q12*q34) == e[s-1]**2
        if j < 2:
            semis.append((n, pends))
    report["semidirected_networks"] = 81
    report["semidirected_fourier_coordinates"] = 81*256
    report["semidirected_pairwise_inverse_checks"] = 81*3
    report["nonfactorizable_central_channel_checked"] = True
    for n, pends in nets:
        ordinary = ordinary_network(n, pends)
        assert sum(ordinary) == 1 and min(ordinary) > 0
        assert ordinary == ordinary_quartet(effective(n), pends)
        assert transform(ordinary) == [network_fourier(pends, n, g) for g in PATTERNS]
    report["independent_ordinary_network_laws"] = len(nets)
    report["independent_ordinary_network_pattern_checks"] = len(nets)*256
    for n, pends in semis:
        ordinary = ordinary_semidirected_network(n, pends)
        assert sum(ordinary) == 1 and min(ordinary) > 0
        assert ordinary == ordinary_quartet(effective(n), pends)
        assert transform(ordinary) == [network_fourier(pends, n, g) for g in PATTERNS]
    report["independent_ordinary_semidirected_laws"] = len(semis)
    report["independent_ordinary_semidirected_pattern_checks"] = len(semis)*256
    pends = [(F(1, 2),)*3]*4
    witnesses = []
    for name, e in [("stochastic_boundary", (F(3, 5), F(1, 5), F(3, 5))),
                    ("continuous_time_boundary", (F(1, 2), F(1, 4), F(1, 2)))]:
        law = ordinary_quartet(e, pends)
        assert admissible(e) and k2p(e)
        assert sum(law) == 1 and min(law) > 0
        assert transform(law) == [quartet(pends, e, g) for g in PATTERNS]
        witnesses.append({"name": name, "eigenvalues": list(map(str, e)),
                          "kernel": list(map(str, kernel(e))),
                          "minimum_site_probability": str(min(law)),
                          "strict_channel": strict(e), "continuous_time": rate_compatible(e)})
    assert kernel((F(3, 5), F(1, 5), F(3, 5)))[2] == 0
    assert F(1, 4) == F(1, 2)**2
    report["witnesses"] = witnesses
    report["runs_lean"] = False
    return report


if __name__ == "__main__":
    result = verify()
    target = ROOT / "checks" / "results.json"
    target.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result, indent=2))
