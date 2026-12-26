"""Replay the alignment gadget and the finite-chain comparison with rational arithmetic."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod

WORST, GUIDE, BEST = range(3)
CHOICES = (WORST, GUIDE, BEST)
TARGET = (F(1, 10), F(3, 10), F(3, 5))


def alignment(choice, rows, blocks):
    """Each emitted column contains explicit (row, residue-index) coordinates."""
    columns = [tuple((row, 0) for row in range(rows))]
    for block in range(blocks):
        for offset in CHOICES:
            bottom = (1, 3 * block + offset + 1)
            column = ((0, block + 1), bottom) if choice == offset else (bottom,)
            columns.append(column)
    return columns


def pair_set(columns):
    return {pair for col in columns for pair in combinations(col, 2)}


def sp_error(estimated, truth):
    return (F(len(truth - estimated), len(truth)) + F(len(estimated - truth), len(estimated))) / 2


def optimal_paths(counts, rows, blocks, mode):
    """Build emitted-state edges and optimize the selected score by integer arithmetic."""
    columns = Counter()
    edges = defaultdict(set)
    for choice, count in enumerate(counts):
        if not count:
            continue
        state = (0,) * rows
        for column in alignment(choice, rows, blocks):
            after = list(state)
            for row, residue in column:
                assert after[row] == residue
                after[row] += 1
            successor = tuple(after)
            columns[column] += count
            edges[state].add((successor, column))
            state = successor
    frontier = {(0,) * rows: (int(mode == "multiply"), {()})}
    for state in sorted(edges, key=sum):
        previous_score, histories = frontier[state]
        for successor, column in edges[state]:
            if mode == "multiply":
                # The column count per complete path is fixed on these inputs.
                score = previous_score * columns[column]
            else:
                factor = {"sum": 1, "wsum": len(column), "wsum2": comb(len(column), 2)}[mode]
                score = previous_score + factor * columns[column]
            choices = histories
            if len(column) == 2 and successor[0] > 1 and column[0][0] == 0:
                index = (column[1][1] - 1) % 3
                choices = {history + (index,) for history in histories}
            old_score, old_histories = frontier.get(successor, (-1, set()))
            if score > old_score:
                frontier[successor] = (score, choices)
            elif score == old_score:
                frontier[successor] = (score, old_histories | choices)
    last = max(frontier, key=sum)
    return frontier[last][1]


def visit_counts(rate, burn, samples, posterior=TARGET):
    states = {(WORST, (0, 0, 0)): F(1)}
    for step in range(burn + samples):
        updated = defaultdict(F)
        for (state, counts), mass in states.items():
            for next_state, p in enumerate(posterior):
                weight = rate * p + (1 - rate if state == next_state else 0)
                if not weight:
                    continue
                next_counts = list(counts)
                if step >= burn:
                    next_counts[next_state] += 1
                updated[next_state, tuple(next_counts)] += mass * weight
        states = updated
    assert sum(states.values()) == 1
    distribution = defaultdict(F)
    for (_, counts), probability in states.items():
        distribution[counts] += probability
    return distribution


def extreme_match_probabilities(rate, burn, samples):
    minimum = maximum = F(0)
    for counts, probability in visit_counts(rate, burn, samples).items():
        modal_probabilities = [p for j, p in enumerate(TARGET) if counts[j] == max(counts)]
        minimum += probability * min(modal_probabilities)
        maximum += probability * max(modal_probabilities)
    return minimum, maximum


def extrema(q):
    return max(-F(3, 10), -F(11, 20) + F(3, 4)*q), min(
        F(1, 5), F(3, 5)*q, -F(1, 50) + F(18, 25)*q)


def check_mixture(q):
    a, g, b = F(1, 10) + F(9, 10)*q, F(3, 10)*(1-q), F(3, 5)*(1-q)
    if q <= F(1, 6):
        parts = [(b-a-g, (2,)), (2*a, (0, 2)), (2*g, (1, 2))]
    elif q <= F(1, 3):
        parts = [(2*(b-a), (1, 2)), (2*(b-g), (0, 2)), (3*(g-b+a), (0, 1, 2))]
    else:
        parts = [(a-b, (0,)), (2*(b-g), (0, 2)), (3*g, (0, 1, 2))]
    assert min(w for w, _ in parts) >= 0 and sum(w for w, _ in parts) == 1
    for j, target in enumerate((a, g, b)):
        assert sum(w / len(group) for w, group in parts if j in group) == target
    assert tuple(sum(w*(TARGET[GUIDE] - TARGET[pick(group)]) for w, group in parts)
                 for pick in (max, min)) == extrema(q)


def check_record(error):
    """Check the independent null law, its mean, and the sharp joint probability."""
    observed = F("0.430"), F("0.078"), F("-0.033")
    a, b, c = (1 + t - error for t in observed)
    probs = ((3-c) / (2*a), (3-c) / (2*b), F(1))
    assert all(0 <= p <= 1 for p in probs)
    laws = [[(t-error, p), (F(-1), 1-p)] for t, p in zip(observed, probs)]
    mean = total = event = F(0)
    for draws in product(*laws):
        values, weights = zip(*draws)
        assert all(-1 <= x <= 1 for x in values)
        probability = prod(weights)
        total += probability
        mean += probability * sum(values) / 3
        if all(abs(x-t) <= error for x, t in zip(values, observed)):
            event += probability
    assert total == 1 and mean == 0
    assert event == (3-c)**2 / (4*a*b)
    for i in range(101):
        s = F(i, 100)
        # Equalizing the first two terms in the budget relaxes their upper caps.
        assert s * (3-c*s)**2 / (4*a*b) <= event
    return event


def check_regret(p, burn, n, rate):
    """Average the centered count differences under the exact retained-count law."""
    competitors = WORST, GUIDE
    gaps = [p[BEST] - p[i] for i in competitors]
    f = [[int(x == i) - int(x == BEST) + gaps[i] for x in CHOICES] for i in competitors]
    assert all(sum(m * y for m, y in zip(p, row)) == 0 for row in f)
    scores = [sum(f[i][x]**2 / gaps[i] for i in competitors) for x in CHOICES]
    bound = max(scores[WORST], sum(m * y for m, y in zip(p, scores)))
    if p == TARGET:
        assert bound == F(24, 5)
    second = [F(0), F(0)]
    diagonal = [F(0), F(0)]
    lower_risk = upper_risk = F(0)
    for counts, mass in visit_counts(rate, burn, n, p).items():
        regrets = [p[BEST] - p[i] for i in CHOICES if counts[i] == max(counts)]
        totals = [sum(c * y for c, y in zip(counts, row)) for row in f]
        assert n*n * max(regrets) <= sum(totals[i]**2 / gaps[i] for i in competitors)
        lower_risk += mass * min(regrets)
        upper_risk += mass * max(regrets)
        for i in competitors:
            second[i] += mass * totals[i]**2
            diagonal[i] += mass * sum(c * y*y for c, y in zip(counts, f[i]))
    assert all(rate * second[i] <= (2-rate)*diagonal[i] for i in competitors)
    assert gaps[WORST] * p[WORST] * (1-rate+rate*p[WORST])**n <= lower_risk
    assert lower_risk <= upper_risk <= (2-rate)*bound / (n*rate)
    if p == TARGET and n*rate > 16*(2-rate):
        assert upper_risk < gaps[GUIDE]


def main():
    assert check_record(F(0)) == F(4133089, 6166160)
    assert check_record(F("0.001")) == F(344763, 513011)
    check_record(F("0.0005"))
    for posterior in (TARGET, (F(0), F(1, 4), F(3, 4)), (F(1, 3), F(0), F(2, 3)),
                      (F(33, 100), F(32, 100), F(35, 100))):
        for burn in (0, 3):
            for n in (1, 2, 6, 9):
                for rate in (F(1), F(2, 5), F(1, 10*(burn+n))):
                    check_regret(posterior, burn, n, rate)
    check_regret(TARGET, 1, 17, F(1))

    for rows in (4, 9, 32):
        for blocks in (1, 2, 3):
            plans = [pair_set(alignment(choice, rows, blocks)) for choice in CHOICES]
            for i in CHOICES:
                for j in CHOICES:
                    expected = 0 if i == j else F(blocks, comb(rows, 2) + blocks)
                    assert sp_error(plans[i], plans[j]) == expected
            for size in range(1, 9):
                for worst in range(size + 1):
                    for guide in range(size + 1 - worst):
                        counts = (worst, guide, size - worst - guide)
                        modes = {c for c in CHOICES if counts[c] == max(counts)}
                        for mode in ("sum", "wsum", "wsum2", "multiply"):
                            paths = optimal_paths(counts, rows, blocks, mode)
                            assert len(paths) == len(modes) ** blocks
                            assert all(len(path) == blocks and set(path) <= modes for path in paths)
                            for path in paths:
                                selected = set(combinations(tuple((i, 0) for i in range(rows)), 2))
                                selected.update(((0, j+1), (1, 3*j + c + 1)) for j, c in enumerate(path))
                                for k in CHOICES:
                                    expected = F(sum(c != k for c in path), comb(rows, 2) + blocks)
                                    assert sp_error(selected, plans[k]) == expected

    for burn in (0, 1, 3):
        for samples in range(1, 17):
            _, slow_max = extreme_match_probabilities(F(1, 10 * (burn + samples)), burn, samples)
            fast_min, _ = extreme_match_probabilities(F(1), burn, samples)
            assert slow_max < TARGET[GUIDE] < fast_min

            for rate in (F(0), F(1, 9), F(3, 5), F(1)):
                q = sum((1-rate)**(burn+t+1) for t in range(samples)) / samples
                lo, hi = extrema(q)
                mn, mx = extreme_match_probabilities(rate, burn, samples)
                assert lo <= TARGET[GUIDE] - mx <= TARGET[GUIDE] - mn <= hi

    for i in range(541):
        check_mixture(F(i, 540))
    assert extrema(F(1, 36))[1] == extrema(F(11, 15))[0] == 0
    observed = F(430 + 78 - 33, 3000)
    assert 1 / (1 + observed - F(1, 1000)) == F(375, 434)
    assert F("0.527") - F("0.097") == F(430, 1000)
    assert F("0.107") - F("0.029") == F(78, 1000)
    assert F("0.066") - F("0.099") == -F(33, 1000)
    print("Exact checks passed for paths, loss, refresh risk, null records and benchmark arithmetic.")


if __name__ == "__main__":
    main()
