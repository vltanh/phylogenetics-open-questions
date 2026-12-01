#!/usr/bin/env python3
"""Reproduce the exact population-model calculation and rank certificate."""
import argparse
import json
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from model import (actual_forward, reduced_count, pendant_factor, flatten, matrix_rank,
                   determinant, certificate_block, selected_rows, selected_columns,
                   root_individual, subtree_distribution, xor_all)


def quartet_rank_ten_minors():
    # The first pair is a rooted cherry in both shapes. All rates equal one.
    rooted_shapes = {
        'balanced': ((0, 1, 1), (2, 3, 2), 3),
        'pectinate': (((0, 1, 1), 2, 2), 3, 3),
    }
    pairs = list(combinations_with_replacement(range(4), 2))
    blocks = [[pair for pair in pairs if xor_all(pair) == charge] for charge in range(4)]
    result = {}
    for shape, tree in rooted_shapes.items():
        block_determinants = []
        for block in blocks:
            matrix = []
            for row in block:
                entries = []
                for col in block:
                    distribution = subtree_distribution(tree, row + col, 1)
                    entries.append(sum((weight * root_individual(charges)
                                        for charges, weight in distribution.items()), F(0)))
                matrix.append(entries)
            block_determinants.append(determinant(matrix))
        result[shape] = block_determinants
    assert result['balanced'] == [F(1, 59373627899904000)] + [F(1, 125829120)] * 3
    assert result['pectinate'] == [F(1, 14495514624000)] + [F(1, 7864320)] * 3
    return {shape: [str(value) for value in block_determinants]
            for shape, block_determinants in result.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='Write the deterministic JSON certificate')
    args = parser.parse_args()
    patterns = list(product(range(4), repeat=5))
    moments = {g: actual_forward(g) for g in patterns}
    for g in patterns:
        assert moments[g] == pendant_factor(g) * reduced_count(g)
    blocks = [certificate_block(i) for i in range(4)]
    assert blocks[1] == blocks[2] == blocks[3]
    dets = [determinant(block) for block in blocks]
    assert dets[0] == F(160296856817, 7038197350156940083200)
    assert dets[1] == F(27403040569, 11119547447836518824017920000)
    assert all(d != 0 for d in dets)
    selected = [[reduced_count(a + b) for h in range(4) for b in selected_columns(h)]
                for g in range(4) for a in selected_rows(g)]
    assert determinant(selected) == dets[0] * dets[1] ** 3
    assert len({a for g in range(4) for a in selected_rows(g)}) == 16
    assert len({b for g in range(4) for b in selected_columns(g)}) == 16

    # Literal site-pattern law by inverse Walsh transform, independently of rank blocks.
    nonzero = {g: q for g, q in moments.items() if q}
    probabilities = {}
    for x in patterns:
        p = sum(((-1 if sum((a & b).bit_count() for a, b in zip(g, x)) % 2 else 1) * q
                 for g, q in nonzero.items()), F(0)) / 1024
        assert p > 0
        probabilities[x] = p
    assert sum(probabilities.values()) == 1

    profile = {}
    for pair in combinations(range(5), 2):
        fourier_rank = matrix_rank(flatten(moments.__getitem__, pair))[0]
        literal_rank = matrix_rank(flatten(probabilities.__getitem__, pair))[0]
        assert fourier_rank == literal_rank == (10 if pair == (3, 4) else 16)
        profile[''.join('abcde'[i] for i in pair)] = literal_rank

    # Control: remove the sole rate change; both genuine splits recover rank ten.
    clock_profile = {''.join('abcde'[i] for i in pair):
                     matrix_rank(flatten(lambda g: actual_forward(g, 1), pair))[0]
                     for pair in [(0, 1), (3, 4)]}
    assert clock_profile == {'ab': 10, 'de': 10}

    # Every four-taxon marginal still has the correct quartet rank ten.
    quartet_ranks = []
    for removed in range(5):
        keep = [i for i in range(5) if i != removed]
        pair = (0, 1)  # The first two retained caterpillar taxa form one unrooted cherry.
        mat = []
        for row in product(range(4), repeat=2):
            values = []
            for col in product(range(4), repeat=2):
                g = [0] * 5
                for i, charge in zip(keep, row + col):
                    g[i] = charge
                values.append(moments[tuple(g)])
            mat.append(values)
        rank = matrix_rank(mat)[0]
        assert rank == 10
        quartet_ranks.append(rank)

    output = dict(model='JC69 + MSC; one changed ancestral population rate',
                  taxa='abcde', rooted_tree='(a,(b,(c,(d,e))))',
                  coalescence_rate=1, root_decay_rate=1,
                  changed_population='bcde', changed_decay_rate=2,
                  node_ages_in_log2_units=[1, 2, 3, 4],
                  actual_fourier_entries=1024, nonzero_fourier_entries=len(nonzero),
                  independent_implementations_agree=True,
                  all_1024_site_probabilities_positive=True,
                  minimum_site_probability=str(min(probabilities.values())),
                  literal_and_fourier_rank_profile=profile,
                  clock_control=clock_profile, quartet_marginal_ranks=quartet_ranks,
                  quartet_rank_ten_minor_blocks=quartet_rank_ten_minors(),
                  reduced_block_determinants=[str(x) for x in dets],
                  reduced_blocks=[[[str(x) for x in row] for row in b] for b in blocks],
                  selected_rows=[selected_rows(i) for i in range(4)],
                  selected_columns=[selected_columns(i) for i in range(4)],
                  selected_16_by_16_determinant=str(determinant(selected)))
    text = json.dumps(output, indent=2) + '\n'
    if args.write:
        Path(__file__).with_name('certificate.json').write_text(text)
    print(text)


if __name__ == '__main__':
    main()
