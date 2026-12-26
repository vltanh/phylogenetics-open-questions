"""Exact fractional SegmentDP and robust two-channel certificates."""

from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as Q
from math import lcm
import json
from pathlib import Path

from library import Segment, Totals, ZERO, read_segment


def maximal_chain(m, n, gain):
    scores = [[Q(0)] * (n + 1) for _ in range(m + 1)]
    previous = [[0] * (n + 1) for _ in range(m + 1)]
    for i in range(1, m + 1):
        for j in range(1, n + 1):
            value, move = max(((scores[i - 1][j], 1),
                               (scores[i][j - 1], 2),
                               (scores[i - 1][j - 1] + gain(i - 1, j - 1), 3)),
                              key=lambda x: x[0])
            scores[i][j], previous[i][j] = value, move
    result = []
    i, j = m, n
    while i and j:
        move = previous[i][j]
        if move == 1:
            i -= 1
        elif move == 2:
            j -= 1
        else:
            i, j = i - 1, j - 1
            result.append((i, j))
    return scores[m][n], tuple(reversed(result))


def ratio(problem, pairs, blend):
    value = problem.components(pairs)
    return value.mix(blend) / value.length


def oracle(problem, blend, level):
    base = problem.baseline

    def gain(i, j):
        cell = problem.cells[i][j]
        return cell.mix(blend) + level * cell.length

    value, pairs = maximal_chain(len(problem.left), len(problem.right), gain)
    return base.mix(blend) - level * base.length + value, pairs


def maximize(problem, blend):
    """Use rational separation to turn a finite additive-DP oracle into exact ratio optimization."""
    lower = ratio(problem, problem.previous, blend)
    excess, witness = oracle(problem, blend, lower)
    if excess == 0:
        return lower, problem.previous
    lower, upper = ratio(problem, witness, blend), Q(1)
    base = problem.baseline
    scale = lcm(base.length.denominator, base.mix(blend).denominator)
    for row in problem.cells:
        for entry in row:
            scale = lcm(scale, entry.length.denominator, entry.mix(blend).denominator)
    bound = int(scale * base.length)
    separation = Q(1, bound**2)
    while upper - lower >= separation:
        target = (lower + upper) / 2
        excess, candidate = oracle(problem, blend, target)
        if excess == 0:
            return target, candidate
        if excess < 0:
            upper = target
        else:
            lower, witness = ratio(problem, candidate, blend), candidate
    return lower, witness


def endpoint_scores(problem, pairs, low, high):
    totals = problem.components(pairs)
    return totals.mix(low) / totals.length, totals.mix(high) / totals.length


def dominates(a, b):
    return (a.global_support >= b.global_support
            and a.local_support >= b.local_support and a.length >= b.length)


def pareto_exact(problem, low, high, limit):
    """Dynamic programming on the (two supports, length saving) frontier."""
    n = len(problem.right)
    previous = [{ZERO: ()} for _ in range(n + 1)]
    for i, local_weights in enumerate(problem.cells):
        row = [{ZERO: ()}]
        for j, delta in enumerate(local_weights, 1):
            candidates = dict(row[-1])
            candidates.update(previous[j])
            for prefix, chain in previous[j - 1].items():
                candidates[prefix.plus(delta)] = chain + ((i, j - 1),)
            front = {}
            ordered = sorted(candidates, key=lambda k: (k.global_support, k.local_support, k.length), reverse=True)
            for key in ordered:
                if not any(dominates(old, key) for old in front):
                    front[key] = candidates[key]
                    if limit is not None and len(front) > limit:
                        return None
            row.append(front)
        previous = row
    scores = ((min(endpoint_scores(problem, pairs, low, high)), pairs) for pairs in previous[-1].values())
    return max(scores, key=lambda x: x[0])


@dataclass(frozen=True)
class Robust:
    lower: Q
    upper: Q
    pairs: tuple
    exact_frontier: bool
    endpoint_dominance: bool


def robust(problem, low, high, limit):
    if low == high:
        value, pairs = maximize(problem, low)
        return Robust(value, value, pairs, False, True)
    original = endpoint_scores(problem, problem.previous, low, high)
    candidates = [problem.previous]
    bounds = []
    for t in (low, (low + high) / 2, high):
        score, pairs = maximize(problem, t)
        bounds.append(score)
        candidates.append(pairs)
    lower, pairs = max(((min(endpoint_scores(problem, c, low, high)), c) for c in candidates),
                       key=lambda r: r[0])
    upper = min(bounds)
    solved = pareto_exact(problem, low, high, limit) if lower < upper and limit != 0 else None
    if solved is not None:
        lower, pairs = solved
        upper = lower
    candidate = endpoint_scores(problem, pairs, low, high)
    return Robust(lower, upper, pairs, solved is not None,
                  all(now >= before for now, before in zip(candidate, original)))


def execute(spec, low, high, limit):
    if not 0 <= low <= high <= 1 or (limit is not None and limit < 0):
        raise ValueError("Blend endpoints must lie in [0,1] in increasing order and frontier limit must be nonnegative")
    problem = read_segment(spec)
    result = robust(problem, low, high, limit)
    before = endpoint_scores(problem, problem.previous, low, high)
    after = endpoint_scores(problem, result.pairs, low, high)
    return {"blend": [str(low), str(high)], "lower": str(result.lower), "upper": str(result.upper),
            "optimal": result.lower == result.upper, "used_exact_frontier": result.exact_frontier,
            "dominates_incumbent": result.endpoint_dominance,
            "incumbent_endpoints": [str(x) for x in before], "candidate_endpoints": [str(x) for x in after],
            "profile_matches": [(i + 1, j + 1) for i, j in result.pairs],
            "alignment": problem.render(result.pairs)}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    choices = parser.add_mutually_exclusive_group()
    choices.add_argument("--blend", default="1/2")
    choices.add_argument("--range", nargs=2, metavar=("LOW", "HIGH"))
    parser.add_argument("--frontier-limit", default="1000", help="Per-cell frontier size, or 'all'")
    args = parser.parse_args()
    try:
        spec = json.loads(args.input.read_text(), parse_float=Q)
        low, high = map(Q, args.range) if args.range else (Q(args.blend), Q(args.blend))
        limit = None if args.frontier_limit == "all" else int(args.frontier_limit)
        report = execute(spec, low, high, limit)
    except (ValueError, KeyError, TypeError, OSError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
