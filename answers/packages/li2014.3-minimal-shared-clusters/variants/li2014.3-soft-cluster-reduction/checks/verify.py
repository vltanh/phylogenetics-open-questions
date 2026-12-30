"""Exhaustive finite and randomized tests of soft-cluster search and reduction."""

import itertools
import json
from functools import lru_cache
from pathlib import Path
from random import Random

from pairs import Sinks, implication_graph, pair
from pairs import solve as fast_solve
from solve import close, minimal_clusters, pair_candidates, reduce_greedily
from solve import solve as slow_solve


def compatible(a, b):
    """Compatible sets have empty intersection or contain one another."""
    return (a & b) in (0, a, b)


def subsets(mask):
    result = []
    s = mask
    while True:
        result.append(s)
        if s == 0:
            return result
        s = (s - 1) & mask


def partitions(mask):
    """All unordered set partitions, by the block containing the least element."""
    if mask == 0:
        yield ()
        return
    bit = mask & -mask
    rest = mask ^ bit
    for s in subsets(rest):
        first = bit | s
        for tail in partitions(mask ^ first):
            yield (first,) + tail


@lru_cache(None)
def all_hierarchies(mask):
    """Independent enumeration of all literal rooted multifurcating trees."""
    if mask.bit_count() == 1:
        return (frozenset([mask]),)
    output = set()
    for parts in partitions(mask):
        if len(parts) < 2:
            continue
        for children in itertools.product(*(all_hierarchies(p) for p in parts)):
            output.add(frozenset([mask]).union(*children))
    return tuple(sorted(output, key=lambda h: (len(h), sorted(h))))


def sibling_unions(hierarchy):
    result = set(hierarchy) | {0}
    for parent in hierarchy:
        below = [c for c in hierarchy if c != parent and not (c & ~parent)]
        children = [c for c in below if not any(c != d and not (c & ~d) for d in below)]
        for flags in itertools.product([False, True], repeat=len(children)):
            union = 0
            for c, use in zip(children, flags):
                if use:
                    union |= c
            result.add(union)
    return result


def stable_family(n, family):
    return [a for a in range(1 << n) if all(compatible(a, c) for c in family)]


def quotient_maps(n, selected):
    """Literal star-plus-outside quotient, independently of solve.py's block code."""
    outside = [i for i in range(n) if not selected & (1 << i)]

    def image(cluster):
        answer = int(bool(cluster & selected))
        for position, old in enumerate(outside, 1):
            if cluster & (1 << old):
                answer |= 1 << position
        return answer

    def preimage(cluster):
        answer = selected if cluster & 1 else 0
        for position, old in enumerate(outside, 1):
            if cluster & (1 << position):
                answer |= 1 << old
        return answer

    return len(outside) + 1, image, preimage


def brute_minimal(stable):
    nontrivial = [a for a in stable if a.bit_count() >= 2]
    return [
        a for a in nontrivial if not any(b != a and not (b & ~a) for b in nontrivial)
    ]


@lru_cache(None)
def all_greedy_lengths(n, family):
    """Enumerate every minimal choice at every stage, without pair-closure code."""
    if n == 1:
        return frozenset([0])
    lengths = set()
    for selected in brute_minimal(stable_family(n, family)):
        qn, image, _ = quotient_maps(n, selected)
        qfamily = tuple(sorted({image(c) for c in family}))
        lengths.update(k + 1 for k in all_greedy_lengths(qn, qfamily))
    return frozenset(lengths)


def check_quotients(n, family):
    stable = set(stable_family(n, family))
    trees = all_hierarchies((1 << n) - 1)
    admissible = [h for h in trees if h <= stable]
    cases = 0
    for selected in brute_minimal(stable):
        cases += 1
        qn, image, preimage = quotient_maps(n, selected)
        qfamily = {image(c) for c in family}
        qstable = set(stable_family(qn, qfamily))
        qtrees = set(all_hierarchies((1 << qn) - 1))
        assert qn + selected.bit_count() == n + 1 and qn < n
        for b in range(1 << qn):
            assert image(preimage(b)) == b
            assert (b in qstable) == (preimage(b) in stable)
        for h in trees:
            if all(compatible(selected, c) for c in h):
                assert frozenset(image(c) for c in h) in qtrees
        for h in admissible:
            if selected in h:
                projected = frozenset(image(c) for c in h)
                assert projected in qtrees and projected <= qstable
                assert len(h) == len(projected) + selected.bit_count()
        leaves = {1 << i for i in range(n) if selected & (1 << i)}
        for qh in qtrees:
            if qh <= qstable:
                lifted = frozenset(preimage(c) for c in qh) | leaves
                assert lifted in trees and lifted <= stable and selected in lifted
                assert len(lifted) == len(qh) + selected.bit_count()
        if selected.bit_count() >= 3:
            assert all(compatible(selected, b) for b in stable)
    return cases


def check_family(n, family, all_seeds=True):
    stable = stable_family(n, family)
    universe = (1 << n) - 1
    seed_masks = (
        range(1 << n)
        if all_seeds
        else [a | b for a, b in itertools.combinations([1 << i for i in range(n)], 2)]
    )
    for seed in seed_masks:
        expected = universe
        for candidate in stable:
            if not (seed & ~candidate):
                expected &= candidate
        result, certificate = close(n, family, seed, certificate=True)
        assert result == expected
        assert close(n, list(reversed(family)), seed) == result
        assert close(n, family, result) == result
        current = seed
        for step in certificate["trace"]:
            assert step["before"] == current and step["input"] in family
            assert not compatible(current, step["input"])
            assert step["after"] == current | step["input"]
            assert step["after"].bit_count() > current.bit_count()
            current = step["after"]
        assert current == result
        m = len(set(family))
        assert certificate["membership_updates"] <= m * n
        assert certificate["compatibility_tests"] <= m * (n + 1)
        assert certificate["queue_pops"] <= m
    nontrivial = [a for a in stable if a.bit_count() >= 2]
    expected_minimal = {
        a for a in nontrivial if not any(b != a and not (b & ~a) for b in nontrivial)
    }
    assert set(minimal_clusters(n, family)) == expected_minimal
    if n >= 2:
        assert pair_candidates(n, family)[0].bit_count() == min(
            a.bit_count() for a in nontrivial
        )
    return len(list(seed_masks))


def check_greedy(n, family):
    stable = set(stable_family(n, family))
    optimum = max(len(h) - n for h in all_hierarchies((1 << n) - 1) if h <= stable)
    sequence = reduce_greedily(n, family)
    for steps, skips in legal_runs(n, tuple(sorted(set(family)))):
        assert steps + skips <= optimum and (steps == optimum) == (skips == 0)
    assert len(sequence) == optimum
    assert all(a in stable for a in sequence)
    assert all(compatible(a, b) for a, b in itertools.combinations(sequence, 2))
    assert all_greedy_lengths(n, tuple(sorted(set(family)))) == frozenset([optimum])


def children(hierarchy, parent):
    below = [c for c in hierarchy if c != parent and not (c & ~parent)]
    return {c for c in below if not any(c != d and not (c & ~d) for d in below)}


def to_tree(hierarchy, mask):
    if mask.bit_count() == 1:
        return str(mask.bit_length() - 1)
    return [to_tree(hierarchy, c) for c in sorted(children(hierarchy, mask))]


@lru_cache(None)
def legal_runs(n, family):
    if n == 1:
        return {(0, 0)}
    stable = stable_family(n, family)
    minimal = set(brute_minimal(stable))
    results = set()
    for selected in stable:
        if selected.bit_count() < 2:
            continue
        qn, image, _ = quotient_maps(n, selected)
        qfamily = tuple(sorted({image(c) for c in family}))
        for steps, skips in legal_runs(qn, qfamily):
            results.add((steps + 1, skips + int(selected not in minimal)))
    return results


def check_reach(graph, n, stable):
    for a, b in itertools.combinations(range(n), 2):
        seed = (1 << a) | (1 << b)
        expected = (1 << n) - 1
        for s in stable:
            if not (seed & ~s):
                expected &= s
        p = pair(n, a, b)
        seen, queue = {p}, [p]
        while queue:
            for x in graph[queue.pop()]:
                if x not in seen:
                    seen.add(x)
                    queue.append(x)
        represented = {
            pair(n, u, v)
            for u, v in itertools.combinations(range(n), 2)
            if expected & (1 << u) and expected & (1 << v)
        }
        assert {x for x in seen if x < n * n} == represented


def check_live(state, n, family, branch):
    from copy import deepcopy

    active = [i for i, block in enumerate(state.blocks) if block]
    position = {a: i for i, a in enumerate(active)}

    def image(c):
        return sum(
            1 << position[label]
            for label in active
            if any(c & (1 << x) for x in state.blocks[label])
        )

    def mask(labels):
        return sum(1 << position[x] for x in labels)

    live = len(active)
    current = {image(c) for c in family}
    stable = stable_family(live, current)
    minimal = set(brute_minimal(stable))
    assert {mask(c) for c in state.clusters()} == minimal
    if live == 1:
        assert state.smallest() is None
        return
    smallest = mask(state.smallest())
    assert smallest in minimal and smallest.bit_count() == min(
        c.bit_count() for c in minimal
    )
    choices = [c for c in stable if c.bit_count() >= 2] if branch else [smallest]
    for c in choices:
        new = deepcopy(state) if branch else state
        new.contract([x for i, x in enumerate(active) if c & (1 << i)])
        check_live(new, n, family, branch)


def check_profile(profile, n, branch=False):
    mask = (1 << n) - 1
    trees = [to_tree(h, mask) for h in profile]
    labels = [str(i) for i in range(n)]
    weights = {x: (i * i + 2 * i) % 5 for i, x in enumerate(labels)}
    data = {"trees": trees, "weights": weights}
    answer = fast_solve(data)
    assert answer["taxa"] == labels
    family = set().union(*profile)
    stable = stable_family(n, family)
    nontrivial = {s for s in stable if s.bit_count() >= 2}
    minimal = set(brute_minimal(stable))

    def encode(group):
        return sum(1 << int(x) for x in group)

    assert len(answer["inclusion_minimal_clusters"]) == len(minimal)
    assert {encode(c) for c in answer["inclusion_minimal_clusters"]} == minimal
    size = min((c.bit_count() for c in nontrivial), default=None)
    assert answer["minimum_size"] == size
    assert {encode(c) for c in answer["minimum_clusters"]} == {
        c for c in nontrivial if c.bit_count() == size
    }

    def score(c):
        return sum(weights[str(i)] for i in range(n) if c & (1 << i))

    value = min((score(c) for c in nontrivial), default=None)
    assert answer["minimum_weight"] == value
    if nontrivial:
        chosen = encode(answer["minimum_weight_cluster"])
        assert chosen in minimal and score(chosen) == value
    graph = implication_graph(trees, {x: i for i, x in enumerate(labels)})
    assert len(graph) <= (len(trees) + 1) * n * n
    assert sum(map(len, graph)) <= 5 * len(trees) * n * n
    check_reach(graph, n, stable)
    check_live(Sinks(graph, n), n, family, branch)
    current = list(profile)
    names = {i: i for i in range(n)}
    blocks = {i: 1 << i for i in range(n)}
    for step in answer["reductions"]:

        def ids(labels, names=names):
            return sum(1 << names[x] for x in labels)

        selected = ids(step["selected"])
        stable_now = stable_family(len(names), set().union(*current))
        assert selected in brute_minimal(stable_now)
        assert selected.bit_count() == min(
            c.bit_count() for c in stable_now if c.bit_count() >= 2
        )
        assert len(step["sibling_groups"]) == len(current)
        for h, groups in zip(current, step["sibling_groups"]):
            sibling = {ids(group) for group in groups}
            assert len(sibling) == len(groups) >= 2 and sum(sibling) == selected
            assert any(sibling <= children(h, p) for p in h)
        assert encode(step["taxa"]) == sum(blocks[x] for x in step["selected"])
        qn, image, _ = quotient_maps(len(names), selected)
        current = [{image(c) for c in h} for h in current]
        new = step["new_label"]
        assert new not in blocks
        blocks[new] = encode(step["taxa"])
        outside = [x for x in sorted(names, key=names.get) if x not in step["selected"]]
        names = {new: 0, **{x: i for i, x in enumerate(outside, 1)}}
        assert len(names) == qn
    assert len(names) == 1
    if n <= 5:
        assert (len(answer["reductions"]), 0) in legal_runs(n, tuple(sorted(family)))
    assert len(answer["reductions"]) == len(reduce_greedily(n, family))


def edge_cases():
    for solve in [fast_solve, slow_solve]:
        for bad in [
            [],
            {},
            {"trees": []},
            {"trees": ["a", "b"]},
            {"trees": [1]},
            {"trees": [["a"]]},
            {"trees": [["a", "a"]]},
            {"trees": [["a", "b"], ["a", "c"]]},
        ]:
            try:
                solve(bad)
            except ValueError:
                continue
            raise AssertionError(bad)
    for weight in [True, -1, 0.5, "1", None]:
        try:
            fast_solve({"trees": ["a"], "weights": {"a": weight}})
        except ValueError:
            continue
        raise AssertionError(weight)
    assert (
        fast_solve({"trees": [["a", "b", "c"]], "weights": {"a": 0, "b": 0, "c": 0}})[
            "minimum_weight"
        ]
        == 0
    )
    assert close(3, iter([3]), 5) == 7
    assert pair_candidates(3, iter([3])) == [3, 7]
    for name, solver in [
        ("example-output.json", slow_solve),
        ("pair-output.json", fast_solve),
    ]:
        folder = Path(__file__).parent
        assert solver(json.loads((folder / "example.json").read_text())) == json.loads(
            (folder / name).read_text()
        )
    for n in [12, 64, 128]:
        leaves = [str(i) for i in range(n)]
        star = leaves
        comb = leaves[0]
        for t in leaves[1:]:
            comb = [comb, t]
        for profile in [[star], [star, comb], [comb, comb]]:
            ans = fast_solve({"trees": profile})
            assert len(ans["reductions"]) == n - 1
            assert all(len(x["selected"]) == 2 for x in ans["reductions"])


def verify():
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    edge_cases()
    check_profile([frozenset({1})], 1)
    family_cases = closure_cases = greedy_cases = hierarchy_cases = profile_cases = 0
    quotient_cases = 0
    for n in range(1, 5):
        relevant = [a for a in range(1 << n) if 2 <= a.bit_count() < n]
        for flags in itertools.product([False, True], repeat=len(relevant)):
            family = [a for a, use in zip(relevant, flags) if use]
            closure_cases += check_family(n, family)
            family_cases += 1
            check_greedy(n, family)
            greedy_cases += 1
            quotient_cases += check_quotients(n, family)
    for n in range(1, 6):
        for hierarchy in all_hierarchies((1 << n) - 1):
            assert set(stable_family(n, hierarchy)) == sibling_unions(hierarchy)
            hierarchy_cases += 1
    for n in range(2, 5):
        trees = all_hierarchies((1 << n) - 1)
        for left in trees:
            for right in trees:
                family = list(left | right)
                brute_soft = sibling_unions(left) & sibling_unions(right)
                assert set(stable_family(n, family)) == brute_soft
                check_family(n, family, all_seeds=False)
                check_greedy(n, family)
                check_profile([left, right], n, branch=True)
                profile_cases += 1
    rng = Random(201403)
    for n, count in [(5, 200), (6, 60), (7, 30)]:
        for _ in range(count):
            family = [a for a in range(1 << n) if rng.randrange(8) == 0]
            closure_cases += check_family(n, family, all_seeds=False)
            family_cases += 1
            if n <= 5:
                check_greedy(n, family)
                greedy_cases += 1
    for n in [5, 6, 7, 8, 9]:
        for _ in range(75):
            profile = []
            for _ in range(rng.randint(1, 5)):
                blocks = [1 << i for i in range(n)]
                hierarchy = set(blocks)
                while len(blocks) > 1:
                    rng.shuffle(blocks)
                    k = rng.randint(2, len(blocks))
                    new = sum(blocks[:k])
                    hierarchy.add(new)
                    blocks = blocks[k:] + [new]
                profile.append(hierarchy)
            check_profile(profile, n)
    return {
        "status": "passed",
        "arbitrary_cluster_families": family_cases,
        "seed_closure_checks": closure_cases,
        "literal_tree_hierarchies": hierarchy_cases,
        "complete_two_tree_profiles": profile_cases,
        "greedy_vs_exhaustive_maximum_hierarchies": greedy_cases + profile_cases,
        "all_minimal_choice_lengths_checked": greedy_cases + profile_cases,
        "literal_minimal_cluster_quotient_cases": quotient_cases,
        "scope": "closure, pair reachability, component maintenance, sibling witnesses, weights, hierarchy optimum and unrestricted run losses",
    }


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
