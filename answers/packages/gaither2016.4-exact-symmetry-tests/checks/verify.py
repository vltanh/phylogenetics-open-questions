#!/usr/bin/env python3
"""Independent finite checks of data, conditional laws, convolution and reduction."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import importlib.util
import json

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("quartet_symmetry", ROOT / "tools/quartet_symmetry.py")
q = importlib.util.module_from_spec(spec)
spec.loader.exec_module(q)


def swap_site(site, pair=(2, 3)):
    s = list(site)
    s[pair[0]], s[pair[1]] = s[pair[1]], s[pair[0]]
    return tuple(s)


def direct_score(loci, pair=(2, 3)):
    """Use full pattern counts and divide the paired L1 sum by two."""
    counts = Counter(tuple(s) for locus in loci for s in locus)
    support = set(counts) | {swap_site(s, pair) for s in counts}
    twice = sum(abs(counts[s] - counts[swap_site(s, pair)]) for s in support)
    assert twice % 2 == 0
    return twice // 2


def direct_histogram(loci, pair=(2, 3)):
    hist = Counter()
    for flips in product((False, True), repeat=len(loci)):
        transformed = [tuple(swap_site(s, pair) if b else tuple(s) for s in locus)
                       for locus, b in zip(loci, flips)]
        hist[direct_score(transformed, pair)] += 1
    return dict(sorted(hist.items()))


def exact_p(loci, pair=(2, 3)):
    observed = direct_score(loci, pair)
    hist = direct_histogram(loci, pair)
    return Fraction(sum(c for t, c in hist.items() if t >= observed), 2 ** len(loci))


def arbitrary_invariant_law(length, salt):
    """Strictly positive locus laws, invariant under one whole-locus swap."""
    sites = tuple(product((0, 1), repeat=4))
    states = tuple(product(sites, repeat=length))
    weights = {}
    for locus in states:
        other = tuple(swap_site(s) for s in locus)
        orbit = min(locus, other)
        code = sum((i + 1 + salt) * (j + 3) * (x + 1)
                   for i, s in enumerate(orbit) for j, x in enumerate(s))
        weights[locus] = 1 + code % (5 + salt)
    total = sum(weights.values())
    return {x: Fraction(w, total) for x, w in weights.items()}


def main():
    report = {}
    # Every binary singleton-locus triple, every randomization sign.
    sites = tuple(product((0, 1), repeat=4))
    checked = 0
    for triple in product(sites, repeat=3):
        loci = [[s] for s in triple]
        expected = direct_histogram(loci)
        rows = q.contrast_rows(loci)
        got, _ = q.exact_locus_histogram(rows)
        site_got, _ = q.exact_site_histogram(rows)
        assert expected == got == site_got
        assert q.score_rows(rows) == direct_score(loci)
        checked += 1
    report["all_binary_three_site_datasets"] = checked

    # Arbitrary alphabet labels, all six taxon transpositions, cancellation and zero loci.
    general = [
        [], [[]],
        [[(0, 0, 0, 1)] * 5, [(0, 0, 1, 0)] * 2],
        [[("A", "C", "G", "T"), ("G", "T", "C", "A")],
         [("X", "Y", "Z", "W")], []],
        [[(61, 4, 0, 60), (61, 4, 60, 0)], [(52, 11, 0, 61)]],
    ]
    for loci in general:
        for pair in combinations(range(4), 2):
            got = q.analyze(loci, pair)
            assert got["histogram"] == direct_histogram(loci, pair)
            assert Fraction(got["tail_probability"]) == exact_p(loci, pair)
    report["arbitrary_alphabet_all_pair_cases"] = len(general) * 6

    # Independent but nonidentically distributed locus laws; sites within a
    # length-two locus need not be independent. Check the complete distribution.
    law_datasets = 0
    law_thresholds = 0
    for lengths in [(2,), (1, 1), (1, 1, 1), (2, 1)]:
        laws = [arbitrary_invariant_law(m, i + 1) for i, m in enumerate(lengths)]
        p_masses = Counter()
        for loci in product(*(law.keys() for law in laws)):
            weight = Fraction(1)
            for law, locus in zip(laws, loci):
                weight *= law[locus]
            p_masses[exact_p(loci)] += weight
            law_datasets += 1
        assert sum(p_masses.values()) == 1
        cumulative = Fraction(0)
        for p, mass in sorted(p_masses.items()):
            cumulative += mass
            assert cumulative <= p
            law_thresholds += 1
    report["invariant_product_law_datasets"] = law_datasets
    report["exact_superuniform_thresholds"] = law_thresholds

    # All simple graphs through five vertices, checked directly on alignments.
    graph_count = 0
    graph_signs = 0
    for n in range(1, 6):
        possible = list(combinations(range(n), 2))
        for mask in range(2 ** len(possible)):
            edges = [e for j, e in enumerate(possible) if mask >> j & 1]
            loci = q.graph_alignment(n, edges)["loci"]
            hist = Counter()
            for signs in product((0, 1), repeat=n):
                transformed = [[swap_site(s) if b else tuple(s) for s in locus]
                               for locus, b in zip(loci, signs)]
                cut = sum(signs[u] != signs[v] for u, v in edges)
                score = direct_score(transformed)
                assert score == 2 * cut
                hist[score] += 1
                graph_signs += 1
            got, _ = q.exact_locus_histogram(q.contrast_rows(loci))
            assert got == dict(sorted(hist.items()))
            for threshold in range(2 * len(edges) + 2):
                assert any(t >= threshold for t in hist) == (max(hist) >= threshold)
            graph_count += 1
    report["complete_graph_encodings"] = graph_count
    report["actual_alignment_cut_witnesses"] = graph_signs

    # Exact failure from treating linked sites as independent randomization units.
    for length in range(1, 13):
        loci = [[(0, 0, 0, 1)] * length]
        block = q.analyze(loci)
        sites_result = q.analyze(loci, units="sites")
        assert Fraction(block["tail_probability"]) == 1
        assert Fraction(sites_result["tail_probability"]) == Fraction(2, 2 ** length)
        opposite = [[swap_site(s) for s in loci[0]]]
        assert q.analyze(opposite, units="sites")["tail_probability"] == sites_result["tail_probability"]
    report["linked_repetition_lengths"] = 12

    # Removing null contrast rows preserves p-values and doubles tail counts.
    zero_cases = 0
    for loci in general:
        a = q.analyze(loci)
        b = q.analyze(loci + [[(0, 0, 0, 0)], []])
        assert a["tail_probability"] == b["tail_probability"]
        assert b["tail_count"] == 4 * a["tail_count"]
        zero_cases += 1
    report["zero_block_invariance_cases"] = zero_cases
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
