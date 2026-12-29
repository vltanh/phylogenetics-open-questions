from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from decoder import copy_tree, decode, disagreements, restrict, splits


def all_trees(labels):
    labels = sorted(labels)
    if len(labels) == 0:
        return [{}]
    if len(labels) == 1:
        return [{labels[0]: set()}]
    if len(labels) == 2:
        a, b = labels
        return [{a: {b}, b: {a}}]
    trees = [{-1: set(labels[:3]), **{leaf: {-1} for leaf in labels[:3]}}]
    for index, leaf in enumerate(labels[3:], start=2):
        extended = []
        for tree in trees:
            for a, neighbors in tree.items():
                for b in neighbors:
                    if a >= b:
                        continue
                    new = copy_tree(tree)
                    new[a].remove(b)
                    new[b].remove(a)
                    new[a].add(-index)
                    new[b].add(-index)
                    new[-index] = {a, b, leaf}
                    new[leaf] = {-index}
                    extended.append(new)
        trees = extended
    return trees


def quartets(taxa):
    return [{*q} for q in combinations(taxa, 4)]


def partitions(taxa):
    for bins in product(range(4), repeat=len(taxa)):
        if set(bins) != set(range(4)):
            continue
        yield tuple({x for x, cell in zip(taxa, bins) if cell == b} for b in range(4))


def witness_sets(taxa, scopes):
    return {frozenset(i for i, scope in enumerate(scopes) if all(scope & part for part in p))
            for p in partitions(taxa)}


def swap_one_source(title, taxa, scopes):
    tested = 0
    source_choices = [all_trees(scope) for scope in scopes]
    for truth in all_trees(taxa):
        observations = [restrict(truth, scope) for scope in scopes]
        for i, tree in enumerate(observations):
            for alternative in source_choices[i]:
                if splits(alternative) == splits(tree):
                    continue
                changed = observations.copy()
                changed[i] = alternative
                inferred = decode(taxa, changed)
                assert splits(inferred) == splits(truth)
                assert disagreements(inferred, changed) == {i}
                tested += 1
    print(f"{title}: {tested} profiles with one swapped source decoded.")


def check_erasure():
    taxa = set(range(5))
    scopes = quartets(taxa) * 2
    tested = 0
    for truth in all_trees(taxa):
        observations = [restrict(truth, scope) for scope in scopes]
        for erase, change in ((0, 5), (5, 0), (3, 1), (9, 2)):
            for new in all_trees(scopes[change]):
                if splits(new) == splits(observations[change]):
                    continue
                input_profile = observations.copy()
                input_profile[change] = new
                inferred = decode(taxa, input_profile, erasures={erase})
                assert splits(inferred) == splits(truth)
                assert disagreements(inferred, input_profile, erasures={erase}) == {change}
                tested += 1
    print(f"{tested} profiles decoded with one corruption and one known erasure.")


def check_ambiguous_radius():
    taxa = set(range(5))
    scopes = quartets(taxa)
    profiles = [[restrict(tree, scope) for scope in scopes] for tree in all_trees(taxa)]
    a, b = next((a, b) for a, b in combinations(profiles, 2)
                if sum(splits(x) != splits(y) for x, y in zip(a, b)) == 2)
    i, j = [i for i, (x, y) in enumerate(zip(a, b)) if splits(x) != splits(y)]
    ambiguous = a.copy()
    ambiguous[i] = b[i]
    assert {k for k, (x, y) in enumerate(zip(ambiguous, a)) if splits(x) != splits(y)} == {i}
    assert {k for k, (x, y) in enumerate(zip(ambiguous, b)) if splits(x) != splits(y)} == {j}
    print("A complete five-taxon quartet profile is ambiguous at the first excluded budget.")


def check_groups():
    taxa = set(range(5))
    scopes = quartets(taxa)
    group = [0] * (3 * len(scopes)) + [1] * len(scopes) + [2] * len(scopes)
    allowable = lambda errors: len({group[i] for i in errors}) <= 1
    tested = 0
    for truth, other in combinations(all_trees(taxa), 2):
        good = [restrict(truth, scope) for scope in scopes]
        wrong = [restrict(other, scope) for scope in scopes]
        input_profile = wrong * 3 + good * 2
        inferred = decode(taxa, input_profile, admissible=allowable)
        assert splits(inferred) == splits(truth)
        assert allowable(disagreements(inferred, input_profile))
        tested += 1
    print(f"{tested} structured profiles decoded with a potentially incorrect majority group.")


def check_exact_criterion():
    rng = Random(203)
    taxa = list(range(5))
    trees = all_trees(taxa)
    possible_scopes = quartets(taxa) + [set(taxa), {0, 1, 2}, {4}, set()]
    checked = 0
    for _ in range(140):
        scopes = rng.choices(possible_scopes, k=rng.randrange(3, 10))
        witnesses = witness_sets(taxa, scopes)
        words = [tuple(splits(restrict(tree, scope)) for scope in scopes) for tree in trees]
        differences = [frozenset(i for i, (x, y) in enumerate(zip(a, b)) if x != y)
                       for a, b in combinations(words, 2)]
        assert min(map(len, differences)) == min(map(len, witnesses))
        family = [frozenset(i for i in range(len(scopes)) if rng.randrange(3) == 0)
                  for _ in range(3)]
        unions = [e | f for e, f in product(family, repeat=2)]
        assert any(w <= union for w, union in product(witnesses, unions)) == any(
            d <= union for d, union in product(differences, unions))
        checked += 1
    print(f"Exact distance and admissibility checked on {checked} indexed scope designs.")


if __name__ == "__main__":
    swap_one_source("Complete quartet collection", set(range(6)), quartets(range(6)))
    swap_one_source("Overlapping five-taxon trees", set(range(6)),
                    [set(range(6)) - {i} for i in range(6)])
    check_erasure()
    check_ambiguous_radius()
    check_groups()
    check_exact_criterion()
