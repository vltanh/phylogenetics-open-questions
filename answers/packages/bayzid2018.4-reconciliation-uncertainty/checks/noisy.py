"""Exact inference for a fixed panel of conditionally independent noisy clade calls."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import prod

import verify


def posterior(full, children, calls):
    """Return panel likelihood, posterior transitions, clade masses and unordered split masses.

    Each mask is a nonempty subset of full. A transition in children[c] is a
    triple (a, b, probability), where a and b partition c. A call is a tuple
    (mask, detected, sensitivity, false_positive_rate). Repeated calls are
    independent conditional on the tree. Use Fraction values for exact inputs.
    """
    if full <= 0:
        raise ValueError("The copy mask must be positive")
    baseline = Fraction(1)
    ratio = defaultdict(lambda: Fraction(1))
    for mask, detected, sensitivity, fp in calls:
        if mask <= 0 or mask & ~full or not isinstance(detected, bool):
            raise ValueError("Invalid clade call")
        sensitivity, fp = Fraction(sensitivity), Fraction(fp)
        if not (0 < sensitivity < 1 and 0 < fp < 1):
            raise ValueError("Call rates must lie strictly between zero and one")
        hit, miss = (sensitivity, fp) if detected else (1 - sensitivity, 1 - fp)
        baseline *= miss
        ratio[mask] *= hit / miss

    prior = {}
    layers = defaultdict(list)
    pending = [full]
    while pending:
        c = pending.pop()
        if c in prior:
            continue
        layers[c.bit_count()].append(c)
        prior[c] = {}
        for a, b, weight in children.get(c, ()):
            if a <= 0 or b <= 0 or a & b or a | b != c:
                raise ValueError("Children must partition their parent")
            a, b = sorted((a, b))
            weight = Fraction(weight)
            if weight < 0 or (a, b) in prior[c]:
                raise ValueError("Negative weight or repeated unordered split")
            prior[c][a, b] = weight
            if weight:
                pending.extend((a, b))
        if not verify.singleton(c) and sum(prior[c].values()) != 1:
            raise ValueError("Conditional split probabilities must sum to one")

    order = [c for size in range(1, full.bit_count() + 1) for c in layers[size]]
    inside, transitions = {}, {}
    for c in order:
        if verify.singleton(c):
            inside[c] = ratio[c]
            continue
        terms = [(a, b, p * inside[a] * inside[b])
                 for (a, b), p in prior[c].items() if p]
        normalizer = sum(term for _, _, term in terms)
        inside[c] = ratio[c] * normalizer
        transitions[c] = [(a, b, term / normalizer) for a, b, term in terms]

    clades, splits = Counter({full: Fraction(1)}), Counter()
    for c in reversed(order):
        for a, b, p in transitions.get(c, ()):
            weight = clades[c] * p
            clades[a] += weight
            clades[b] += weight
            splits[a, b] += weight
    return baseline * inside[full], transitions, clades, splits


def statistics(full, leaf_map, splits):
    """Project posterior copy splits into compact records for verify.optimum."""
    leaf, root, interior, split = (Counter() for _ in range(4))
    species = {}
    remaining = full
    while remaining > 0:
        bit = remaining & -remaining
        species[bit] = 1 << leaf_map[bit.bit_length() - 1]
        leaf[species[bit]] += 1
        remaining ^= bit

    layers = defaultdict(list)
    for a, b in splits:
        layers[(a | b).bit_count()].append((a, b))
    for size in range(2, full.bit_count() + 1):
        for a, b in layers[size]:
            x, y = sorted((species[a], species[b]))
            species[a | b] = x | y
            weight = splits[a, b]
            interior[x | y] += weight
            split[x, y] += weight
    root[species[full]] = 1
    return leaf, root, interior, split


def estimate(full, children, calls, leaf_map, n, d=1, ell=1, stem=False, allowed=None):
    """Compute the minimum expected loss and duplication score and a minimizing species tree."""
    remaining = full
    while remaining > 0:
        bit = remaining & -remaining
        if not 0 <= leaf_map[bit.bit_length() - 1] < n:
            raise ValueError("A copy maps outside the species set")
        remaining ^= bit
    _, _, _, splits = posterior(full, children, calls)
    return verify.optimum(n, statistics(full, leaf_map, splits), d, ell, stem, allowed)


def _records(tree):
    """List every realized copy clade and its immediate split, including unsplit tips."""
    records = {}

    def walk(node):
        if isinstance(node, int):
            c = 1 << node
            records[c] = None
        else:
            a, b = sorted(map(walk, node))
            c = a | b
            records[c] = (a, b)
        return c

    walk(tree)
    return records


def _tree_weight(records, table):
    return prod((sum(Fraction(p) for a, b, p in table.get(c, ())
                     if tuple(sorted((a, b))) == pair)
                 for c, pair in records.items() if pair), start=Fraction(1))


def _enumerate(full, children, calls):
    """Score complete trees directly by conditional test probabilities."""
    weights = {}
    for tree in verify.trees(full):
        records = _records(tree)
        weight = _tree_weight(records, children)
        for mask, detected, sensitivity, fp in calls:
            p = sensitivity if mask in records else fp
            weight *= p if detected else 1 - p
        weights[tree] = weight
    z = sum(weights.values())
    return z, {g: w / z for g, w in weights.items()}


def _check_orthology(full, law, leaf_map, host, splits):
    """Locate each separating vertex and find species LCAs by direct clade containment."""
    species = _records(host)
    copies = [i for i in range(full.bit_length()) if full & (1 << i)]

    def lca(mask):
        below = {leaf_map[i] for i in copies if mask & (1 << i)}
        return min((c for c in species if all(c & (1 << j) for j in below)), key=int.bit_count)

    expected = Counter()
    for gene, weight in law.items():
        for c, pair in _records(gene).items():
            if not pair or lca(c) in tuple(map(lca, pair)):
                continue
            for i, j in combinations(copies, 2):
                both = (1 << i) | (1 << j)
                if all(side & both for side in pair):
                    expected[i, j] += weight
    for i, j in combinations(copies, 2):
        assert expected[i, j] == verify.probability_of_orthology(splits, leaf_map, host, i, j)


def _check(full, children, calls, leaf_map, n):
    evidence, table, clades, splits = posterior(full, children, calls)
    z, law = _enumerate(full, children, calls)
    assert z == evidence
    observed, joint = Counter(), Counter()
    for g, w in law.items():
        records = _records(g)
        assert _tree_weight(records, table) == w
        for c, pair in records.items():
            observed[c] += w
            if pair:
                joint[pair] += w
    assert observed == clades and joint == splits
    for c, rows in table.items():
        assert sum(w for _, _, w in rows) == 1
        assert all(joint[a, b] == observed[c] * w for a, b, w in rows)

    stats = statistics(full, leaf_map, splits)
    assert stats == verify.taxon_summary([(tuple((w, g) for g, w in law.items()), leaf_map)])
    for stem in (False, True):
        costs = {}
        for host in verify.trees((1 << n) - 1):
            if not stem:
                _check_orthology(full, law, leaf_map, host, splits)
            dup, loss = Counter(), Counter()
            distribution = Counter()
            for gene, weight in law.items():
                d, l = verify.direct_events(gene, host, leaf_map, stem)
                for event, count in d.items():
                    dup[event] += weight * count
                for event, count in l.items():
                    loss[event] += weight * count
                distribution[sum(d.values()), sum(l.values())] += weight
            assert (dup, loss) == verify.projected_summary(host, stats, stem)
            assert distribution == verify.cost_distribution(table, leaf_map, host, stem, full)
            costs[host] = dup, loss
        for d, ell in ((1, 1), (2, 3)):
            best, tree = estimate(full, children, calls, leaf_map, n, d, ell, stem)
            assert best == min(verify.mean_score(*v, d, ell) for v in costs.values())
            direct, = (v for h, v in costs.items() if _records(h) == _records(tree))
            assert best == verify.mean_score(*direct, d, ell)
    return law


def check_decisions():
    """A clade panel on duplicated copies yields different MAP and posterior-risk decisions."""
    full = 15
    labels = (0, 0, 1, 2)
    sample = tuple((Fraction(1, 15), t) for t in verify.trees(full))
    prior, _ = verify.copy_split_table(sample, 4)
    assert all(_tree_weight(_records(t), prior) == p for p, t in sample)
    calls = [(mask, sign, Fraction(2, 3), Fraction(1, 3))
             for mask, sign in ((5, True), (7, False), (11, True), (13, True))]
    law = _check(full, prior, calls, labels, 3)
    assert posterior(full, prior, calls)[0] == Fraction(46, 15 * 81)
    map_gene, = (t for t, p in law.items() if p == max(law.values()))
    assert map_gene == (((0, 2), 3), 1) and law[map_gene] == Fraction(8, 46)
    hosts = [((0, 1), 2), ((0, 2), 1), (0, (1, 2))]
    for stem in (False, True):
        def score(gene, host):
            return verify.mean_score(*verify.direct_events(gene, host, labels, stem), 1, 1)
        point = [score(map_gene, h) for h in hosts]
        risks = [sum(w * score(g, h) for g, w in law.items()) for h in hosts]
        assert point == [3, 7, 6]
        assert risks == [Fraction(x, 46) for x in (225, 204, 219)]
        best, tree = estimate(full, prior, calls, labels, 3, stem=stem)
        assert best == risks[1] and _records(tree) == _records(hosts[1])
        assert risks[0] - best == Fraction(21, 46)

    _check(full, prior, calls, labels, 4)
    _check(full, prior, [], labels, 4)


def check_sparse():
    """Test missing taxa, repeated measurements, impossible clades and sparse priors."""
    sample = ((Fraction(1, 3), ((0, 1), (2, 3))),
              (Fraction(2, 3), ((0, 2), (1, 3))))
    prior, _ = verify.copy_split_table(sample, 4)
    prior[15].append((1, 14, Fraction(0)))
    calls = [(3, True, Fraction(9, 10), Fraction(1, 5)),
             (3, False, Fraction(4, 5), Fraction(1, 9)),
             (5, True, Fraction(3, 4), Fraction(1, 2)),
             (7, True, Fraction(7, 8), Fraction(1, 10)),
             (15, False, Fraction(5, 6), Fraction(1, 4)),
             (1, True, Fraction(3, 5), Fraction(1, 5))]
    _check(15, prior, calls, (0, 0, 2, 1), 4)
    genes = verify.trees(31)
    denom = sum(range(1, len(genes) + 1))
    sample = tuple((Fraction(i, denom), g) for i, g in enumerate(genes, 1))
    dense, _ = verify.copy_split_table(sample, 5)
    _check(31, dense, calls, (2, 1, 1, 0, 2), 4)
    _check(1, {}, [(1, False, Fraction(3, 5), Fraction(2, 5))], (0,), 3)
    _check(13, {13: [(8, 5, 1)], 5: [(1, 4, 1)]}, [], (2, 0, 1, 1), 3)


if __name__ == "__main__":
    check_decisions()
    check_sparse()
    print("Tree laws, clade and split masses, orthology, cost laws and species decisions agree.")
