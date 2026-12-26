"""Independent tests of actual-alignment certificates and rooted reconstruction."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import random
import sys

TOOLS = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1] / 'tools'
sys.path.insert(0, str(TOOLS))
from quartet_symmetry import analyze
from rooted_inference import build_tree, infer


def leaves(t):
    return frozenset((t,)) if isinstance(t, int) else frozenset().union(*(leaves(x) for x in t))


def clusters(t):
    if isinstance(t, int):
        return {frozenset((t,))}
    return {leaves(t)}.union(*(clusters(x) for x in t))


@lru_cache(None)
def trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    answer = []
    first, rest = labels[0], labels[1:]
    for bits in product((0, 1), repeat=len(rest)):
        left = (first,) + tuple(x for x, bit in zip(rest, bits) if bit)
        right = tuple(x for x, bit in zip(rest, bits) if not bit)
        if not right:
            continue
        for a in trees(left):
            for b in trees(right):
                answer.append((a, b))
    return tuple(answer)


def displayed_triples(t):
    all_clusters = clusters(t)
    answer = []
    for triple in combinations(sorted(leaves(t)), 3):
        sizes = {pair: min(len(c) for c in all_clusters if set(pair) <= c)
                 for pair in combinations(triple, 2)}
        pair = min(sizes, key=sizes.get)
        assert sum(x == sizes[pair] for x in sizes.values()) == 1
        answer.append((*pair, next(x for x in triple if x not in pair)))
    return answer


def build_checks():
    count = 0
    for n in (3, 4, 5):
        for t in trees(tuple(range(n))):
            rebuilt = build_tree(range(n), displayed_triples(t))
            assert clusters(rebuilt) == clusters(t)
            count += 1
    try:
        build_tree(range(3), [(0, 1, 2), (0, 2, 1)])
    except ValueError:
        pass
    else:
        raise AssertionError('Incompatible triples must not yield a tree')
    return count


def actual_certificate_checks():
    rng = random.Random(20261129)
    count = 0
    for _ in range(30):
        loci = [[[rng.choice(('A', 'B', 'C')) for _ in range(4)]
                 for _ in range(rng.randrange(4))] for _ in range(rng.randrange(6))]
        for pair in combinations(range(4), 2):
            exact = analyze(loci, swap=pair)
            certified = analyze(loci, swap=pair, method='certified')
            assert Q(exact['tail_probability']) <= Q(certified['certificate_p_value'])
            assert exact['raw_count_statistic'] == certified['raw_count_statistic']
            assert certified['is_exact_p_value'] is False
            count += 1
    return count


def inference_checks():
    # These data have an evident balanced split; every triple has one fixed
    # cherry and two completely aligned nonzero contrasts.
    data = {'taxa': ['a', 'b', 'c', 'd'], 'loci': [[[0, 0, 1, 1]]] * 128}
    wanted = clusters(((0, 1), (2, 3)))
    for mode in ('certified', 'exact'):
        result = infer(data, alpha=Q(1, 100), method=mode)
        assert result['status'] == 'resolved'
        assert clusters(result['tree']) == wanted
        assert Q(result['unconditional_wrong_tree_bound']) == Q(1, 25)
    zero = infer({'taxa': ['a', 'b', 'c'], 'loci': [[[0, 0, 0]]] * 5})
    assert zero['status'] == 'unresolved'
    assert zero['tree'] is None and zero['newick'] is None
    empty = infer({'taxa': ['a', 'b', 'c'], 'loci': []})
    assert empty['status'] == 'unresolved'
    return 4


if __name__ == '__main__':
    print({'complete_rooted_trees': build_checks(),
           'actual_alignment_certificates': actual_certificate_checks(),
           'end_to_end_inference_cases': inference_checks()})
