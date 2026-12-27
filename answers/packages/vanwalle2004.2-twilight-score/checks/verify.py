"""Finite comparisons for the exact score and the box-robust optimizer."""

from fractions import Fraction
from itertools import combinations, product
from random import Random

from score import bayes_pair, benchmark, best_for_size, expected_moments, robust_gain, robust_pair


def chains(edges):
    points = tuple(sorted(edges))
    for size in range(len(points)+1):
        for subset in combinations(points, size):
            if all(a < c and b < d for (a,b),(c,d) in zip(subset, subset[1:])):
                yield subset


def weighted_score(scenarios, predictions, penalty):
    result = Fraction(0)
    for p, refs in scenarios:
        a, b = benchmark(refs, predictions)
        result += p*(a+penalty*b)
    return result


def test_scenarios(rng):
    candidates = {
        "AB": frozenset(product(range(2), range(3))),
        "AC": frozenset(product(range(2), range(2))),
        "BC": frozenset(product(range(2), range(2))),
    }
    all_chains = {key: tuple(chains(edges)) for key, edges in candidates.items()}
    count = 0
    for _ in range(65):
        scenarios = []
        for i in range(4):
            observed = {key: frozenset(rng.choice(legal)) for key, legal in all_chains.items()
                        if rng.randrange(4)}
            scenarios.append((Fraction(i+1, 10), observed))
        moments = expected_moments(scenarios, candidates)
        penalty = Fraction(rng.randrange(5), 2)
        exact = {key: bayes_pair(term, penalty) for key, term in moments.items()}
        incumbent = {key: choice[1] for key, choice in exact.items()}
        predicted = sum(x[0] for x in exact.values())
        assert predicted == weighted_score(scenarios, incumbent, penalty)
        for values in product(*all_chains.values()):
            assert weighted_score(scenarios, dict(zip(candidates, values)), penalty) <= predicted
            count += 1
    return count


def exact_difference(assignment, old, new, penalty):
    def score(prediction):
        if not prediction:
            return 0
        return sum(assignment[e][0]+penalty*assignment[e][1]/len(prediction)
                   for e in prediction)
    return score(new)-score(old)


def test_boxes(rng):
    checked = 0
    grid = tuple(product(range(3), range(3)))
    for _ in range(150):
        selected = rng.sample(grid, 4)
        possible = tuple(chains(selected))
        ranges = {}
        for edge in selected:
            a, b = sorted(Fraction(rng.randrange(9), 8) for _ in range(2))
            c, d = sorted(Fraction(rng.randrange(9), 8) for _ in range(2))
            ranges[edge] = ((a,b),(c,d))
        corners = [dict(zip(selected, point))
                   for point in product(*(tuple(product(*ranges[e])) for e in selected))]
        old = rng.choice(possible)
        penalty = Fraction(rng.randrange(8), 3)
        best, candidate = robust_pair(ranges, old, penalty)
        brute = {}
        for prediction in possible:
            value = min(exact_difference(x, old, prediction, penalty) for x in corners)
            assert value == robust_gain(ranges, old, prediction, penalty)
            brute[prediction] = value
            checked += len(corners)
        assert best == brute[candidate] == max(brute.values())
        assert best >= 0
    return checked


def test_sparse_and_witness(rng):
    for _ in range(120):
        weights = {(i,j): rng.randrange(-8,5) for i,j in product(range(4),range(3))
                   if rng.randrange(3)}
        options = tuple(chains(weights))
        for size in range(5):
            values = [sum(weights[e] for e in c) for c in options if len(c) == size]
            answer = best_for_size(weights, size)
            if not values:
                assert answer is None
            else:
                assert answer[0] == max(values)
                assert answer[1] in options and len(answer[1]) == size
                assert sum(weights[e] for e in answer[1]) == answer[0]

    e, f = (0,0), (1,1)
    outcomes = (
        (Fraction(3,4), {"P": frozenset((e,))}),
        (Fraction(1,4), {"P": frozenset((f,))}),
    )
    values = []
    for candidate in ((), (e,), (f,), (e,f)):
        d = weighted_score(outcomes, {"P": candidate}, 0)
        m = weighted_score(outcomes, {"P": candidate}, 1)-d
        values.append((d,m))
    assert values == [(0,0), (Fraction(3,4),Fraction(3,4)),
                      (Fraction(1,4),Fraction(1,4)), (1,Fraction(1,2))]

    boxes = {e: ((Fraction(1,8),Fraction(1,4)),)*2,
             f: ((Fraction(3,4),Fraction(7,8)),)*2}
    delta, action = robust_pair(boxes, (e,), 1)
    assert delta >= 1 and action == (f,)


if __name__ == "__main__":
    rng = Random(1433)
    nominal = test_scenarios(rng)
    corners = test_boxes(rng)
    test_sparse_and_witness(rng)
    print(f"Compared {nominal:,} joint predictions under finite reference scenarios.")
    print(f"Compared {corners:,} corner scores to certify robust switching.")
    print("Checked 120 sparse alignment grids, a strict robust switch and a recall–precision tradeoff.")
