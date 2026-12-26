"""Exact reference-length weighted posterior and robust Align-m pair scoring."""

from bisect import bisect_left
from collections import defaultdict
from fractions import Fraction
from itertools import groupby


def benchmark(references, predictions):
    """Reference maps contain precisely the eligible sequence pairs in one bin."""
    denominator = sum(map(len, references.values()))
    if denominator == 0:
        return Fraction(0), Fraction(0)
    hits = 0
    modeler = Fraction(0)
    for pair, ref in references.items():
        predicted = predictions[pair]
        tp = len(ref.intersection(predicted))
        hits += tp
        if predicted:
            modeler += Fraction(len(ref) * tp, len(predicted))
    return Fraction(hits, denominator), modeler / denominator


def expected_moments(scenarios, candidates):
    """Joint reference scenarios are weighted maps of the in-bin reference pairs."""
    sensitivity = {key: defaultdict(Fraction) for key in candidates}
    modeler = {key: defaultdict(Fraction) for key in candidates}
    total = 0
    for probability, references in scenarios:
        probability = Fraction(probability)
        if probability < 0:
            raise ValueError("scenario probabilities must be nonnegative")
        total += probability
        denominator = sum(map(len, references.values()))
        if denominator == 0:
            continue
        for pair, ref in references.items():
            share = probability / denominator
            for edge in ref.intersection(candidates[pair]):
                sensitivity[pair][edge] += share
                modeler[pair][edge] += share * len(ref)
    if total != 1:
        raise ValueError("scenario probabilities must sum to one")
    return {key: {edge: (sensitivity[key][edge], modeler[key][edge])
                  for edge in edges} for key, edges in candidates.items()}


def _frontier(weights, limit):
    """Best increasing chains at every exact size under fixed additive weights."""
    points = tuple(sorted(weights))
    levels = sorted({y for _, y in points})
    ranks = [bisect_left(levels, y) for _, y in points]
    groups = [tuple(ids) for _, ids in groupby(range(len(points)), key=lambda i: points[i][0])]
    prior = [weights[edge] for edge in points]
    pointers = [None, [None] * len(points)]
    yield Fraction(0), ()
    for size in range(1, limit + 1):
        possible = [i for i, cost in enumerate(prior) if cost is not None]
        if not possible:
            return
        last = max(possible, key=prior.__getitem__)
        value = prior[last]
        path = []
        for step in range(size, 0, -1):
            path.append(points[last])
            last = pointers[step][last]
        yield value, tuple(reversed(path))
        if size == limit:
            return

        tree = [None] * (len(levels)+1)
        following, parent = [None] * len(points), [None] * len(points)
        for group in groups:
            # Read all points of this source coordinate before inserting them.
            for i in group:
                y = ranks[i]
                winner = None
                while y:
                    j = tree[y]
                    if j is not None and (winner is None or prior[j] > prior[winner]):
                        winner = j
                    y -= y & -y
                if winner is not None:
                    following[i] = prior[winner] + weights[points[i]]
                    parent[i] = winner
            for i in group:
                if prior[i] is None:
                    continue
                y = ranks[i]+1
                while y < len(tree):
                    j = tree[y]
                    if j is None or prior[i] > prior[j]:
                        tree[y] = i
                    y += y & -y
        pointers.append(parent)
        prior = following


def best_for_size(weights, size):
    result = None
    for cardinality, item in enumerate(_frontier(weights, size)):
        if cardinality == size:
            result = item
    return result


def _capacity(edges, cap):
    if cap is not None and cap < 0:
        raise ValueError("cardinality cap must be nonnegative")
    cap0 = min(len({i for i, _ in edges}), len({j for _, j in edges}))
    return min(cap0, cap) if cap is not None else cap0


def bayes_pair(moments, penalty, cap=None):
    """Optimize expected weighted fD + penalty*fM for one tested pair."""
    penalty = Fraction(penalty)
    if penalty < 0:
        raise ValueError("the modeler weight must be nonnegative")
    limit = _capacity(moments, cap)
    ratio = next((Fraction(b, a) for a, b in moments.values() if a), Fraction(0))
    if all(b == ratio*a for a, b in moments.values()):
        values = _frontier({e: a for e, (a, _) in moments.items()}, limit)
        return max(((value*(1+penalty*ratio*_coefficient(len(chain))), chain)
                    for value, chain in values), key=lambda result: result[0])
    best = Fraction(0), ()
    for size in range(1, limit+1):
        weights = {e: a+penalty*b/size for e, (a, b) in moments.items()}
        candidate = best_for_size(weights, size)
        if candidate is not None and candidate[0] > best[0]:
            best = candidate
    return best


def _coefficient(size):
    return Fraction(1, size) if size else Fraction(0)


def _worst(coefficient, interval):
    lower, upper = interval
    return coefficient * (lower if coefficient >= 0 else upper)


def robust_gain(boxes, baseline, candidate, penalty):
    """Worst possible score difference over the simultaneous product box."""
    old = _coefficient(len(baseline))
    new = _coefficient(len(candidate))
    return sum(
        _worst(int(e in candidate)-int(e in baseline), a) +
        penalty*_worst(new*(e in candidate)-old*(e in baseline), b)
        for e, (a, b) in boxes.items()
    )


def robust_pair(boxes, baseline, penalty, cap=None):
    """Optimize the box-wise lower gain, with a deterministic fallback at zero."""
    baseline = tuple(sorted(baseline))
    if any(e not in boxes for e in baseline) or len(set(baseline)) != len(baseline):
        raise ValueError("the incumbent must be a chain of available edges")
    if any(a >= b or c >= d for ((a,c),(b,d)) in zip(baseline, baseline[1:])):
        raise ValueError("the incumbent must be strictly increasing in both coordinates")
    if penalty < 0:
        raise ValueError("the modeler weight must be nonnegative")
    if any(not 0 <= lo <= hi <= 1 for pair in boxes.values() for lo, hi in pair):
        raise ValueError("each uncertainty interval must lie in [0, 1]")
    limit = _capacity(boxes, cap)
    if len(baseline) > limit:
        raise ValueError("the cap must admit the incumbent")

    old_set = frozenset(baseline)
    old = _coefficient(len(baseline))
    constant = -sum(a[1] + penalty*old*b[1]
                    for e, (a, b) in boxes.items() if e in old_set)
    best = Fraction(0), baseline
    for size in range(1, limit+1):
        new = _coefficient(size)
        weights = {}
        for e, (a, b) in boxes.items():
            if e in old_set:
                weights[e] = a[1] + penalty * (old*b[1] + _worst(new-old, b))
            else:
                weights[e] = a[0] + penalty*new*b[0]
        candidate = best_for_size(weights, size)
        if candidate is not None and constant+candidate[0] > best[0]:
            best = constant+candidate[0], candidate[1]
    return best
