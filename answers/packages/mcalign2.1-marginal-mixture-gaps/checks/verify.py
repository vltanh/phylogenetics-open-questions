"""Full path enumeration, exact hidden vs displayed scoring, and tail sweeps."""

from fractions import Fraction as F
from itertools import groupby, product
from math import comb
from random import Random

from mixture import GapLaw, Model, TailEnvelope, align


def paths(n, m, last=""):
    if not n and not m:
        yield ""
    if n and m:
        yield from ("M" + s for s in paths(n - 1, m - 1, "M"))
    if n and last != "Y":
        yield from ("X" + s for s in paths(n - 1, m, "X"))
    if m and last != "X":
        yield from ("Y" + s for s in paths(n, m - 1, "Y"))


def duration(law, k, terminal, labeled):
    first = len(law.head) + 1
    if k < first:
        return 1 - sum(law.head[:k - 1]) if terminal else law.head[k - 1]
    entries = [a * r ** (k - first) * (1 if terminal else 1 - r)
               for a, r in law.tail]
    if labeled:
        return max(entries, default=0)
    return sum(entries)


def score(x, y, s, model, labeled=False):
    blocks = [(kind, len(tuple(run))) for kind, run in groupby(s)]
    i, j = 0, 0
    value = model.hazard * (1 - model.hazard) ** len(s)
    last = "M"
    for left, (kind, k) in enumerate(blocks):
        if kind == "M":
            for pos in range(k):
                if last == "M" or pos > 0:
                    value *= 1 - model.open_x - model.open_y
                value *= model.matches[x[i], y[j]]
                i, j = i + 1, j + 1
        elif kind == "X":
            value *= model.open_x * duration(model.law_x, k, left + 1 == len(blocks), labeled)
            i += k
        else:
            value *= model.open_y * duration(model.law_y, k, left + 1 == len(blocks), labeled)
            j += k
        last = kind
    assert (i, j) == (len(x), len(y))
    return value


def verify_sweeps(rng):
    cases = 0
    for _ in range(42):
        h = rng.randrange(5)
        tails = ((F(1, 6), F(0)), (F(1, 3), F(5, 7)), (F(1, 2), F(9, 10)))
        if h:
            tails = tuple((a/2, r) for a, r in tails)
        law = GapLaw((F(1, 2*h),) * h if h else (), tails)
        length = rng.randrange(8, 99)
        weights, _ = law.tables(length, F(6, 7))
        first = h + 1
        env = TailEnvelope(weights, first)
        anchor = [F(rng.randrange(17), rng.randrange(1, 10)) for _ in range(length)]
        for t in range(length + 1):
            found = env.at(t, anchor[t-first] if t >= first else F(0))
            possible = [(anchor[a] * weights[t - a], a) for a in range(t - first + 1)]
            answer = max(possible, key=lambda p:(p[0], -p[1]), default=(0,0))
            assert found == answer
            cases += 1
    return cases


def verify_alignments(rng):
    laws = [
        GapLaw((), ((F(1, 2), F(0)), (F(1, 2), F(5, 6)))),
        GapLaw((F(1, 4), F(1, 8)), ((F(1, 8), F(1, 3)), (F(1, 2), F(11, 13)))),
        GapLaw((F(1, 2), F(1, 4), F(1, 4)), ()),
        GapLaw((F(1, 2),), ((F(1, 2), F(0)),)),
        GapLaw((), ((F(1, 4), F(3, 8)), (F(1, 4), F(3, 8)), (F(1, 2), F(3, 8)))),
    ]
    total = comparisons = 0
    for n, m in product(range(6), repeat=2):
        for repeat in range(7):
            x, y = ("".join(rng.choice("AC") for _ in range(k)) for k in (n, m))
            same = F(rng.randrange(6, 13), 7)
            matches = {(a,b): same if a == b else 2 - same for a,b in product("AC", repeat=2)}
            mod = Model(matches, F(rng.randrange(1, 4), 9), F(rng.randrange(1, 4), 9),
                        F(rng.randrange(1, 4), 23), rng.choice(laws), rng.choice(laws))
            weights = {s:score(x,y,s,mod) for s in paths(n,m)}
            best, trace = align(x, y, mod)
            total_weight = align(x, y, mod, forward=True)
            assert total_weight == sum(weights.values())
            assert best == max(weights.values(), default=0)
            if best:
                assert weights[trace] == best
            comparisons += 1
            total += len(weights)
    return comparisons,total


def check_finite_quadrature():
    # The two nodes are 1/2 ± sqrt(3)/6 with weights 1/2. Odd terms cancel.
    def nodes_moment(k):
        return sum(F(comb(k, j), 2 ** (k-j)) * F(1, 12) ** (j//2)
                   for j in range(0, k+1, 2))
    for k in range(4):
        assert nodes_moment(k) == F(1, k+1)

    x, y = "ACC", "AC"
    model = Model({(a,b): F(3,2) if a == b else F(1,2)
                   for a,b in product("AC",repeat=2)}, F(1,5), F(1,5), F(1,10),
                  GapLaw((), ((F(1), F(1,2)),)), GapLaw((), ((F(1), F(1,2)),)))
    def moment_weight(path, moment):
        value = model.hazard * (1 - model.hazard) ** len(path)
        i = j = 0
        last = "M"
        for kind, block in groupby(path):
            k = len(tuple(block))
            if kind == "M":
                for pos in range(k):
                    if pos or last == "M":
                        value *= 1 - model.open_x - model.open_y
                    value *= model.matches[x[i], y[j]]
                    i, j = i+1, j+1
            else:
                is_final = i+k == len(x) and j == len(y) if kind == "X" else (
                    i == len(x) and j+k == len(y)
                )
                value *= model.open_x * (moment(k-1) - (0 if is_final else moment(k)))
                i, j = (i+k,j) if kind == "X" else (i,j+k)
            last = kind
        return value
    for path in paths(len(x), len(y)):
        assert moment_weight(path, nodes_moment) == moment_weight(path, lambda k: F(1,k+1))
    print("Two-node quadrature preserves all observed path weights in the uniform example")


def counterexample():
    law = GapLaw((), ((F(1,2),F(1,10)),(F(1,2),F(4,5))))
    for n,m in [(4,3),(5,3),(5,4),(6,4)]:
        for x,y in product(map("".join,product("AC",repeat=n)),
                           map("".join,product("AC",repeat=m))):
            model = Model({(a,b): F(3,2) if a == b else F(1,2)
                           for a,b in product("AC",repeat=2)}, F(1,5), F(1,5),
                          F(1,10), law, law)
            ordinary = list(paths(n,m))
            marginal = {s:score(x,y,s,model) for s in ordinary}
            labeled = {s:score(x,y,s,model,True) for s in ordinary}
            a, b = set(k for k in marginal if marginal[k]==max(marginal.values())), set(
                k for k in labeled if labeled[k]==max(labeled.values()))
            if len(a) == len(b) == 1 and a != b:
                best, pick = align(x,y,model)
                assert len(a) == 1 and pick in a
                print("strict hidden/MAP split", x, y, sorted(a), sorted(b), best,
                      marginal[next(iter(b))], labeled[next(iter(a))], labeled[next(iter(b))])
                return
    raise AssertionError("no strict witness found")


if __name__ == "__main__":
    rng = Random(6501)
    sweeps = verify_sweeps(rng)
    comparisons, paths_checked = verify_alignments(rng)
    check_finite_quadrature()
    counterexample()
    print(f"{sweeps:,} envelope sweep checks; {comparisons} sequence/model fixtures; "
          f"{paths_checked:,} complete displayed alignments enumerated")
