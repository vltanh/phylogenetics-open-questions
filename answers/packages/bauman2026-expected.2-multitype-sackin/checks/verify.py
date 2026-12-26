"""Compare compressed recurrences to exact explicit branching histories."""

from collections import defaultdict
from fractions import Fraction as Q

from solve import dco_correction_bracket, dco_expectations, sackin_mean, typed_expectations


def explicit_typed(rates, law, start, end):
    """Independently track every sorted multiset of (type, depth) pairs."""
    histories = {((start, 0),): Q(1)}
    d = len(rates)
    for n in range(1, end + 1):
        states = defaultdict(lambda: [Q(0), [Q(0)] * d])
        for leaves, mass in histories.items():
            counts = [0] * d
            depths = [0] * d
            for t, h in leaves:
                counts[t] += 1
                depths[t] += h
            compressed = states[tuple(counts)]
            compressed[0] += mass
            for j, value in enumerate(depths):
                compressed[1][j] += mass * value
        yield {counts: (mass, tuple(depths)) for counts, (mass, depths) in states.items()}

        if n == end:
            break
        dest = defaultdict(Q)
        for leaves, mass in histories.items():
            total = sum(rates[t] for t, _ in leaves)
            for leaf, (t, h) in enumerate(leaves):
                other = leaves[:leaf] + leaves[leaf+1:]
                for j, k, p in law[t]:
                    after = tuple(sorted(other + ((j,h+1),(k,h+1))))
                    dest[after] += mass * rates[t] * p / total
        histories = dest


def typed_checks():
    models = [
        ((1,), (((0, 0, Q(1)),),)),
        ((1, 4), (((0, 1, Q(1)),), ((0, 1, Q(1)),))),
        ((1, 3), (
            ((0, 0, Q(2, 5)), (1, 1, Q(3, 5))),
            ((0, 1, Q(1, 4)), (1, 1, Q(3, 4))),
        )),
        ((3, 2, 5), (
            ((1, 2, Q(1, 2)), (0, 0, Q(1, 2))),
            ((0, 2, Q(1, 3)), (2, 2, Q(2, 3))),
            ((1, 1, Q(3, 4)), (0, 2, Q(1, 4))),
        )),
    ]
    matched = 0
    for rates, law in models:
        for start in range(len(rates)):
            for n, (fast, full) in enumerate(zip(
                    typed_expectations(rates, law, 7, start),
                    explicit_typed(rates, law, start, 7)), start=1):
                assert sum(prob for prob, _ in fast.values()) == 1
                assert fast == full
                matched += len(fast)
                if len(rates) == 1:
                    assert sackin_mean(fast) == 2*n*(sum(Q(1,k) for k in range(1,n+1))-1)
    return matched


def explicit_dco(a, b, end):
    histories = {(0,): Q(1)}
    for n in range(1, end + 1):
        yield (sum(sum(depths) * mass for depths, mass in histories.items()),
               sum(depths[-1] * mass for depths, mass in histories.items()))
        if n == end:
            break
        weights = (Q(1),) if n == 1 else (Q(1),) * (n-2) + (a,b)
        total = sum(weights)
        new = defaultdict(Q)
        for depths, mass in histories.items():
            for i, rate in enumerate(weights):
                latest = depths[i] + 1
                old = tuple(sorted(depths[:i] + depths[i+1:]))
                new[old + (latest,latest)] += mass * rate / total
        histories = new


def dco_checks():
    for a,b in [(Q(1),Q(1)), (Q(2),Q(4)), (Q(1,4),Q(1,5)), (Q(14),Q(1,2))]:
        assert list(dco_expectations(a,b,9)) == list(explicit_dco(a,b,9))
        low, high = dco_correction_bracket(a,b,80)
        tighter_low, tighter_high = dco_correction_bracket(a,b,200)
        assert low <= tighter_low <= tighter_high <= high
        if a+b == 2:
            assert low == high == 0
    assert list(dco_expectations(2,4,15)) == list(dco_expectations(3,3,15))


def perron_example():
    # Rates 1 and 4 with one daughter of each type.
    alpha, v, w = Q(2), (Q(2,3),Q(1,3)), (Q(3,4),Q(3,2))
    a = ((0,4),(1,0))
    b = ((1,4),(1,4))
    assert sum(w[i]*v[i] for i in range(2)) == 1
    assert tuple(sum(a[i][j]*v[j] for j in range(2)) for i in range(2)) == tuple(
        alpha*x for x in v)
    assert tuple(sum(w[i]*a[i][j] for i in range(2)) for j in range(2)) == tuple(
        alpha*x for x in w)
    beta = sum(w[i]*b[i][j]*v[j] for i in range(2) for j in range(2))
    flows = [[w[i]*b[i][j]*v[j]/beta for j in range(2)] for i in range(2)]
    assert [sum(row) for row in flows] == [sum(x) for x in zip(*flows)]
    assert beta/alpha == Q(9,4)


if __name__ == "__main__":
    print(f"{typed_checks()} exact count-state comparisons to explicit typed histories")
    dco_checks()
    print("36 exact reset-model comparisons and four tail-bracket checks")
    perron_example()
    print("Two-type Perron coefficient 9/4 and balanced ancestral flow verified")
