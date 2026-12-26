"""Exact rooted-triple GLASS probabilities, with no simulation or joint-locus states.

Each branch input is exp(-length in that population's coalescent units).
Fraction inputs therefore give exact probabilities, e.g. 1/2 means length log(2).
The three taxa are A,B,C and the species topology is AB|C.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product


def rate(n):
    return n * (n - 1) // 2


def add(p, q, scale=Q(1)):
    out = p.copy()
    for k, v in q.items():
        out[k] = out.get(k, Q(0)) + scale * v
        if out[k] == 0:
            del out[k]
    return out


def multiply(p, q):
    out = {}
    for i, a in p.items():
        for j, b in q.items():
            k = i + j
            out[k] = out.get(k, Q(0)) + a * b
    return {k: v for k, v in out.items() if v}


def flow(p, target_rate):
    """Convolve sum p[r] exp(-r t) with exp(-target_rate t).

    Only strictly descending total-lineage transitions are used; resonance
    cannot occur.  Keeping equal integer exponents together is essential.
    """
    out = {}
    for r, a in p.items():
        assert r > target_rate
        c = a / (r - target_rate)
        out[target_rate] = out.get(target_rate,Q(0)) + c
        out[r] = out.get(r,Q(0)) - c
    return {r:a for r,a in out.items() if a}


def evaluate(p, x):
    return sum((a * x ** k for k, a in p.items()), Q(0))


def evaluate_law(law, x):
    """Share a power table across states, so no hidden repeated exponentiation."""
    degree = max((r for p in law.values() for r in p),default=0)
    powers = [Q(1)]
    for _ in range(degree):
        powers.append(powers[-1]*x)
    return {s:sum((a*powers[r] for r,a in p.items()),Q(0)) for s,p in law.items()}


def propagate(initial, caps):
    """Forward killed Kingman law on a rectangular positive-count grid.

    A transition merges a same-colour pair.  All cross-colour mergers kill.
    For one colour this is the ordinary lineage-count death process.
    """
    states = list(product(*(range(1, n + 1) for n in caps)))
    states.sort(key=sum, reverse=True)
    law = {s: ({rate(sum(s)): initial.get(s, Q(0))}
               if initial.get(s, Q(0)) else {}) for s in states}
    for s in states:
        for j, n in enumerate(s):
            if n > 1:
                child = s[:j] + (n - 1,) + s[j + 1:]
                law[child] = add(law[child], flow(law[s], rate(sum(child))),
                                 Q(rate(n)))
    return law


def death(n, x):
    return {s[0]:v for s,v in evaluate_law(propagate({(n,): Q(1)}, (n,)),x).items()}


def root_distribution(counts, branches):
    """Unnormalised no-AB-crossing law at the root for one locus.

    branches = (exp(-t_A), exp(-t_B), exp(-t_C), exp(-t_AB)).
    Terminal populations may have distinct sizes; t_C need not equal
    t_A + t_AB when coalescent units differ among populations.
    """
    a, b, c = counts
    xa, xb, xc, xab = map(Q, branches)
    if min(counts) < 1 or not all(0 < x <= 1 for x in (xa, xb, xc, xab)):
        raise ValueError("positive allele counts and 0 < exp(-length) <= 1 required")
    da, db, dc = death(a, xa), death(b, xb), death(c, xc)
    ab0 = {(i, j): da[i] * db[j] for i in da for j in db}
    ab = evaluate_law(propagate(ab0,(a,b)),xab)
    return {(i, j, k): v * dc[k] for (i, j), v in ab.items() for k in dc}


def forward_spectrum(counts, root_law):
    """An alternative forward calculation, used only for independent checks."""
    law = propagate(root_law, counts)
    survival, error = {}, {}
    for (a, b, c), p in law.items():
        survival = add(survival, p)
        error = add(error, p, Q(c * (a + b)))
    return survival, error


@lru_cache(None)
def backward_family(caps):
    """Construct the all-count backward certificates proved in the Lean draft.

    At a state s, P_s = seed_s X^q + sum_child rate * lowerFlow(q,P_child).
    Store each exponent once; build states in increasing total-count order.
    """
    states = list(product(*(range(1,n+1) for n in caps)))
    states.sort(key=sum)
    family = {}
    for s in states:
        a,b,c = s
        q = rate(a+b+c)
        polynomials = [{q:Q(1)}, {q:Q(a*b)}, {q:Q(c*(a+b))}]
        for j,n in enumerate(s):
            if n > 1:
                child = s[:j] + (n-1,) + s[j+1:]
                for p,child_p in zip(polynomials,family[child]):
                    for r,v in child_p.items():
                        assert r < q
                        coefficient = rate(n)*v/(q-r)
                        p[r] = p.get(r,Q(0)) + coefficient
                        p[q] = p.get(q,Q(0)) - coefficient
        family[s] = tuple({r:v for r,v in p.items() if v} for p in polynomials)
    return family


def spectrum(counts, root_law):
    """Unnormalised survival and bad-root-event density, x=exp(-root time)."""
    family = backward_family(tuple(counts))
    survival,error = {},{}
    for s,mass in root_law.items():
        survival = add(survival,family[s][0],mass)
        error = add(error,family[s][2],mass)
    return survival,error


def join(p, q):
    """Marked polynomial product: (S,E)*(T,F)=(ST,ET+SF)."""
    s, e = p
    t, f = q
    return multiply(s, t), add(multiply(e, t), multiply(s, f))


def error_probability(designs, branches):
    """Exact error for nonempty independent loci, arbitrary count triples.

    All root populations have the same coalescent clock across loci.  Branch
    factors may be shared or a separate quadruple supplied for every locus.
    """
    designs = list(designs)
    if not designs:
        raise ValueError("at least one locus required")
    if len(branches) == 4 and not isinstance(branches[0], (list, tuple)):
        branches = [branches] * len(designs)
    if len(branches) != len(designs):
        raise ValueError("one branch tuple per locus required")
    pair = ({0: Q(1)}, {})
    for counts, times in zip(designs, branches):
        pair = join(pair, spectrum(counts, root_distribution(counts, times)))
    assert 0 not in pair[1]
    return sum((a / k for k, a in pair[1].items()), Q(0))


def equal_population_error(designs, x, y):
    """Pendant A/B length=-log(x), internal length=-log(y)."""
    return error_probability(designs, (x, x, x * y, y))


if __name__ == "__main__":
    import json
    import sys
    from pathlib import Path
    if len(sys.argv) == 2:
        data = json.loads(Path(sys.argv[1]).read_text())
        if "equal_population" in data:
            e = equal_population_error(data["counts"],
                Q(data["equal_population"]["x"]),Q(data["equal_population"]["y"]))
        else:
            e = error_probability(data["counts"],data["branch_factors"])
        print(json.dumps({"error_exact":str(e),"success_exact":str(1-e),
                          "error_decimal":float(e)},indent=2))
        raise SystemExit(0)
    for x, y in [(Q(1), Q(1, 2)), (Q(1, 2), Q(1, 2)),
                 (Q(1, 10), Q(1, 2)), (Q(1), Q(9, 10))]:
        alleles = equal_population_error([(2, 2, 2)], x, y)
        loci = equal_population_error([(1, 1, 1)] * 2, x, y)
        print(f"x={x}, y={y}: one locus/two alleles error={alleles}; "
              f"two loci/one allele error={loci}; difference={alleles-loci}")
