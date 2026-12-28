"""Exhaustive reference checks for metric budgets, posterior bounds and A*."""

from fractions import Fraction as Q
from itertools import combinations, product
from functools import lru_cache
from math import inf
from random import Random

from ama_radius import Problem, convolve_bound, exact_pair_profiles, first_improvement, search, unconstrained_pair_costs


@lru_cache(maxsize=None)
def all_displays(lengths):
    if not any(lengths):
        return ((),)
    output = []
    for indicator in product((0, 1), repeat=len(lengths)):
        if not any(indicator) or any(step > n for step, n in zip(indicator, lengths, strict=True)):
            continue
        col = tuple(i for i, used in enumerate(indicator) if used)
        child = tuple(n - step for step, n in zip(indicator, lengths, strict=True))
        output.extend((col,) + suffix for suffix in all_displays(child))
    return tuple(output)


def partner_labels(display, lengths):
    progress = [0] * len(lengths)
    labels = {}
    for col in display:
        for a in col:
            for b in range(len(lengths)):
                if a != b:
                    labels[a, progress[a], b] = progress[b] if b in col else None
        for a in col:
            progress[a] += 1
    return labels


def distance(left, right):
    return sum(label != right[pos] for pos, label in left.items())


def coherent_tables(lengths, atoms):
    tables = {(a, b): [[0] * lengths[b] for _ in range(lengths[a])]
              for a, b in combinations(range(len(lengths)), 2)}
    projected = []
    for mass, display in atoms:
        labels = partner_labels(display, lengths)
        projected.append((mass, labels))
        for (a, i, b), j in labels.items():
            if a < b and j is not None:
                tables[a, b][i][j] += mass
    return tables, projected


def risk(labels, posterior):
    return sum(mass * distance(labels, reference) for mass, reference in posterior)


def assert_search_result(result, problem, values, full_exact):
    candidate = partner_labels(result.display, problem.lengths)
    anchor = partner_labels(problem.anchor, problem.lengths)
    use = distance(anchor, candidate)
    lookup = next(loss for labels, loss in values if labels == candidate)
    assert (use, lookup) == (result.distance, result.loss)
    exact = min(loss for labels, loss in values if distance(anchor, labels) <= result.radius)
    assert 0 <= result.ball_lower <= exact <= result.loss
    assert 0 <= result.global_lower <= full_exact <= result.loss
    assert result.ball_proved == (result.ball_lower == result.loss)
    if result.ball_proved:
        assert result.loss == exact
    if result.global_proved:
        assert result.loss == full_exact


def randomized():
    rng = Random(12107)
    checked = 0
    for _ in range(32):
        lengths = rng.choice(((2, 2, 2), (2, 3, 1), (2, 1, 0), (1, 1, 1, 1)))
        displays = all_displays(lengths)
        count = rng.randint(2, 6)
        weights = [rng.randint(1, 9) for _ in range(count)]
        atoms = tuple((Q(w, sum(weights)), rng.choice(displays)) for w in weights)
        tables, posterior = coherent_tables(lengths, atoms)
        anchor_display = rng.choice(displays)
        anchor = partner_labels(anchor_display, lengths)
        all_labels = (partner_labels(a, lengths) for a in displays)
        values = [(labels, risk(labels, posterior)) for labels in all_labels]
        exact = min(loss for _, loss in values)
        problem = Problem(lengths, anchor_display, tables)
        assert problem.anchor_loss == risk(anchor, posterior)
        for labels, loss in values:
            d = distance(anchor, labels)
            assert problem.bound_at_distance(d) <= loss
            if loss <= problem.anchor_loss:
                assert d <= problem.global_radius()

        hop, result = first_improvement(problem)
        expected_hop = min((distance(anchor, labels) for labels, loss in values if loss < problem.anchor_loss),
                           default=None)
        assert hop == expected_hop
        if hop is None:
            assert result.global_proved
        else:
            assert result.distance == hop and result.loss < problem.anchor_loss

        for radius in (0, 2, 5, problem.global_radius(), None):
            solution = search(problem, radius)
            assert_search_result(solution, problem, values, exact)
            assert solution.ball_proved
            if radius is None:
                assert solution.global_proved

            anytime = search(problem, radius, max_expansions=1)
            assert_search_result(anytime, problem, values, exact)
            checked += 2
    print(f"{checked} exact and interrupted searches agreed with exhaustive MSA bounds.")


def pair_profile_checks():
    rng = Random(252)
    checked = 0
    for _ in range(10):
        lengths = (2, 3)
        atoms = [(Q(1, 5), rng.choice(all_displays(lengths))) for _ in range(5)]
        tables, _ = coherent_tables(lengths, atoms)
        problem = Problem(lengths, rng.choice(all_displays(lengths)), tables)
        pair, = problem.pairs.values()
        exact = exact_pair_profiles(pair, 5)
        unconditioned = unconstrained_pair_costs(pair)
        for (i, j), profile in exact.items():
            wanted = {}
            for cols in all_displays((lengths[0] - i, lengths[1] - j)):
                at, score, spent = [i, j], 0, 0
                for col in cols:
                    delta, cost = pair.step(*at, 0 in col, 1 in col)
                    score += delta
                    spent += cost
                    for row in col:
                        at[row] += 1
                wanted[spent] = min(wanted.get(spent, inf), score)
            assert profile == wanted
            assert min(profile.values()) == unconditioned[i, j]
            checked += len(profile)
    print(f"{checked} exact suffix distance/cost entries agreed with pairwise enumeration.")


def consistency_checks():
    rng = Random(11)
    lengths = (2, 2, 2)
    displays = all_displays(lengths)
    atoms = [(Q(1, 5), rng.choice(displays)) for _ in range(5)]
    tables, _ = coherent_tables(lengths, atoms)
    problem = Problem(lengths, rng.choice(displays), tables)
    pairs = problem.pairs
    profiles = {k: exact_pair_profiles(p, 6) for k, p in pairs.items()}
    unconditioned = {k: unconstrained_pair_costs(p) for k, p in pairs.items()}
    checks = strict = 0
    for at in product(range(3), repeat=3):
        lower = sum(tbl[at[a], at[b]] for (a, b), tbl in unconditioned.items())
        for budget in range(7):
            h = convolve_bound((t[at[a], at[b]] for (a, b), t in profiles.items()), budget)
            assert h >= lower
            if h > lower:
                strict += 1
            for indicator in product((0, 1), repeat=3):
                if not any(indicator) or any(s and c == n for s, c, n in zip(indicator, at, lengths, strict=True)):
                    continue
                col = tuple(a for a, si in enumerate(indicator) if si)
                loss, d = problem.step(at, col)
                if d <= budget:
                    after = tuple(c + s for c, s in zip(at, indicator, strict=True))
                    tail = convolve_bound((t[after[a], after[b]] for (a, b), t in profiles.items()), budget - d)
                    assert h <= loss + tail
                    checks += 1
    print(f"{checks} A* consistency inequalities checked, {strict} state/budget bounds strictly stronger.")


def coherent_plateau():
    lengths = (2, 2, 2)
    optimum = ((1,), (0, 1, 2), (0, 2))
    anchor = ((0,), (0, 1, 2), (1, 2))
    third = ((2,), (1,), (1,), (0, 2), (0,))
    tables, posterior = coherent_tables(lengths, ((Q(5, 11), optimum), (Q(5, 11), anchor),
                                                 (Q(1, 11), third)))
    problem = Problem(lengths, anchor, tables)
    move, result = first_improvement(problem)
    assert move == 12 and result.global_proved
    assert result.loss == Q(68, 11) and problem.anchor_loss == Q(70, 11)
    small = search(problem, 11)
    assert small.ball_proved and small.loss == Q(70, 11)
    assert search(problem, 11, metric_bound=False).expansions > small.expansions
    anchor_labels = partner_labels(anchor, lengths)
    brute = [(distance(partner_labels(a, lengths), anchor_labels),
              risk(partner_labels(a, lengths), posterior)) for a in all_displays(lengths)]
    assert min(loss for d, loss in brute if d <= 11) == Q(70, 11)
    assert min(loss for _, loss in brute) == Q(68, 11)
    dominant, _ = coherent_tables(lengths, ((Q(3, 5), anchor), (Q(2, 5), optimum)))
    simple = Problem(lengths, anchor, dominant)
    assert simple.anchor_loss == Q(24, 5) and simple.global_radius() == 0
    assert search(simple).expansions == 0
    print("Verified a first improving hop of 12, and a separate margin-certified radius-zero case.")


def nucleotide_model():
    # The event choice is M with probability 1/2, a residue on one side with
    # probability 1/5 each, or stop with probability 1/10.
    # Emissions are uniform on ACGT except for the paired copy probability.
    sequences = ("AC", "AGT", "AT")

    def exact_pair(x, y):
        weighted = []

        def visit(i, j, mass, matched):
            if i == len(x) and j == len(y):
                weighted.append((mass * Q(1, 10), matched))
                return
            if i < len(x):
                visit(i + 1, j, mass * Q(1, 20), matched)
            if j < len(y):
                visit(i, j + 1, mass * Q(1, 20), matched)
            if i < len(x) and j < len(y):
                emission = Q(9, 40) if x[i] == y[j] else Q(1, 120)
                visit(i + 1, j + 1, mass * Q(1, 2) * emission, matched + ((i, j),))

        visit(0, 0, Q(1), ())
        normalizer = sum(w for w, _ in weighted)
        return tuple((w / normalizer, path) for w, path in weighted)

    posteriors, tables = {}, {}
    for a, b in combinations(range(len(sequences)), 2):
        posteriors[a, b] = exact_pair(sequences[a], sequences[b])
        tables[a, b] = [[sum(w for w, path in posteriors[a, b] if (i, j) in path)
                        for j in range(len(sequences[b]))] for i in range(len(sequences[a]))]
    lengths = tuple(map(len, sequences))
    null = tuple((a,) for a, n in enumerate(lengths) for _ in range(n))
    problem = Problem(lengths, null, tables)

    def independent_risk(display):
        labels = partner_labels(display, lengths)
        total = 0
        for (a, b), atoms in posteriors.items():
            for w, path in atoms:
                left = dict(path)
                right = {v: u for u, v in path}
                total += w * (sum(labels[a, i, b] != left.get(i) for i in range(lengths[a]))
                              + sum(labels[b, j, a] != right.get(j) for j in range(lengths[b])))
        return total

    result = search(problem)
    assert result.global_proved
    assert result.loss == independent_risk(result.display)
    assert result.loss == min(independent_risk(a) for a in all_displays(lengths))
    print("Three synthetic nucleotide rows agree with a normalized pair-HMM path enumeration.")


def check_iterable_row_lengths():
    direct = Problem((1, 1), ((0, 1),), {(0, 1): ((Q(2, 3),),)})
    from_iter = Problem(iter((1, 1)), direct.anchor, {(0, 1): ((Q(2, 3),),)})
    assert search(from_iter) == search(direct)


if __name__ == "__main__":
    check_iterable_row_lengths()
    randomized()
    pair_profile_checks()
    consistency_checks()
    coherent_plateau()
    nucleotide_model()
