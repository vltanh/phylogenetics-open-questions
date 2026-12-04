"""Exhaustive synthetic gall code distances and adversarial repair trials."""

from collections import Counter
from itertools import combinations, permutations
import json
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from subnetwork_repair import (
    gall_signature,
    project_signature,
    repair_gall,
    triple_occurrences,
    weighted_ambiguity,
)


def galls(taxa):
    seen = set()
    for h in taxa:
        others = tuple(x for x in taxa if x != h)
        for order in permutations(others):
            for k in range(len(others)+1):
                first, second = order[:k], order[k:]
                canonical = h, frozenset((first, second))
                if canonical not in seen:
                    seen.add(canonical)
                    yield h, first, second


def observations(net, mask):
    return tuple(gall_signature(*net, t) for t in mask)


def split_budget(values):
    total = sum(values)
    return min(max(sum(parts), total-sum(parts))
               for k in range(len(values)+1) for parts in combinations(values, k))


def swap_pair(taxa, triple):
    h, x, y = triple
    outside = tuple(u for u in taxa if u not in triple)
    return (h, outside[:-1] + (x,y), outside[-1:]), (h, outside[:-1] + (y,x), outside[-1:])


def check_exact_distance(stats):
    rng = random.Random(1371801)
    taxa = (0,1,2,3)
    subsets = tuple(combinations(taxa,3))+(taxa,)
    candidates = list(galls(taxa))
    for case in range(27):
        schedule = rng.choices(subsets, k=7)
        weights = [rng.randrange(1,11) for t in schedule]
        hybrid = None if case % 2 == 0 else rng.choice(taxa)
        erased = set(rng.sample(range(len(weights)), case % 3))
        occurrences = triple_occurrences(taxa, schedule, hybrid=hybrid)
        expected_unweighted = min(len(set(ix)-erased) for ix in occurrences.values())
        exact, chosen = weighted_ambiguity(occurrences, weights, erased=erased)
        codes = [observations(g, schedule) for g in candidates if hybrid is None or g[0] == hybrid]
        actual_unweighted, actual_weighted = len(schedule), sum(weights)
        for left, right in combinations(codes,2):
            differing = [weights[i] for i, (x,y) in enumerate(zip(left,right)) if x != y and i not in erased]
            actual_unweighted = min(actual_unweighted, len(differing))
            actual_weighted = min(actual_weighted, split_budget(differing))
            stats["codeword_pairs"] += 1
        assert actual_unweighted == expected_unweighted
        assert actual_weighted == exact
        if hybrid is not None and chosen[0] != hybrid:
            chosen = (hybrid, *(x for x in chosen if x != hybrid))
        a, b = swap_pair(taxa, chosen)
        differing = {i for i,(x,y) in enumerate(zip(observations(a,schedule),observations(b,schedule))) if x!=y}
        key = tuple(sorted(chosen))
        assert differing == set(occurrences[key])
        left, right = observations(a,schedule), observations(b,schedule)
        remaining = differing-erased
        total = sum(weights[i] for i in remaining)
        def cost(indices):
            part = sum(weights[i] for i in indices)
            return max(part,total-part)
        side = min((part for k in range(len(remaining)+1)
                    for part in combinations(sorted(remaining),k)),key=cost)
        received = tuple(None if i in erased else right[i] if i in side else left[i]
                         for i in range(len(schedule)))
        to_left = sum(weights[i] for i,r in enumerate(received) if r is not None and r != left[i])
        to_right = sum(weights[i] for i,r in enumerate(received) if r is not None and r != right[i])
        assert max(to_left,to_right) == exact
        stats["coverage_radius_cases"] += 1
        stats["ambiguity_witnesses"] += 1


def test_repair(stats):
    rng = random.Random(8383)
    for n in range(4,7):
        taxa = tuple(range(n))
        nets = list(galls(taxa))
        candidate_masks = [t for size in range(3,n+1) for t in combinations(taxa,size)]
        for trial in range(35):
            schedule = [taxa]*7+rng.choices(candidate_masks,k=10)
            erased = set(rng.sample(range(len(schedule)),trial%4))
            actual = rng.choice(nets)
            wrong = rng.choice(nets)
            true_input = observations(actual,schedule)
            false_input = observations(wrong,schedule)
            known = actual[0] if trial%2 == 0 else None
            occ = triple_occurrences(taxa,schedule,hybrid=known)
            weights = [rng.randrange(1,10) for _ in schedule]
            threshold,_ = weighted_ambiguity(occ,weights,erased=erased)
            changed = set()
            remaining = threshold-1
            shuffled = list(range(len(schedule)))
            rng.shuffle(shuffled)
            for i in shuffled:
                if i not in erased and weights[i] <= remaining:
                    remaining -= weights[i]
                    changed.add(i)
            inputs = tuple(None if i in erased else false_input[i] if i in changed else true_input[i]
                           for i in range(len(schedule)))
            result,repaired = repair_gall(taxa,schedule,inputs,weights,known)
            assert gall_signature(*result,taxa) == gall_signature(*actual,taxa)
            assert repaired == true_input
            stats["weighted_repairs"] += 1
            stats["corrupted_records"] += sum(inputs[i] != true_input[i] for i in changed)
            stats["erased_records"] += len(erased)

    taxa = (0,1,2,3)
    a,b = swap_pair(taxa,(0,1,3))
    schedule = [(0,1,2)] + [t for t in combinations(taxa,3) if t != (0,1,2) for _ in range(5)]
    inputs = list(observations(a,schedule))
    for triple in ((0,1,3),(0,2,3),(1,2,3)):
        i = schedule.index(triple)
        inputs[i] = gall_signature(*b,triple)
    _, complete = repair_gall(taxa,schedule,inputs)
    assert complete == observations(a,schedule)
    stats["nonuniform_local_certificate"] += 1


def check_projection(stats):
    for network in galls(tuple(range(5))):
        for n in (3,4,5):
            for subset in combinations(range(5),n):
                direct = gall_signature(*network,subset)
                for triple in combinations(subset,3):
                    assert project_signature(direct,triple) == gall_signature(*network,triple)
                    stats["composition_checks"] += 1


if __name__ == "__main__":
    stats = Counter()
    check_exact_distance(stats)
    test_repair(stats)
    check_projection(stats)
    print(json.dumps(dict(stats), sort_keys=True, indent=2))
