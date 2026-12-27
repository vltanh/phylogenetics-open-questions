from fractions import Fraction as F
from itertools import chain, combinations, product
from pathlib import Path
from random import Random
import json
import sys


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from anneal import (acyclic, batch_graph, by_priority, contract, parallel_anneal,
                    quotient, reachable, score, sequential_anneal)


def posterior_terms(rows, alignments):
    """Compute exact match and gap marginals from finite coherent posteriors."""
    owner = {x: i for i, row in enumerate(rows) for x in row}
    hist = [{x: set(block) for block in alignment for x in block}
            for alignment in alignments]
    out = {}
    for x, y in combinations(sorted(owner), 2):
        i, j = owner[x], owner[y]
        if i == j:
            continue
        matches = sum(y in h[x] for h in hist)
        gap_x = sum(not h[x].intersection(rows[j]) for h in hist)
        gap_y = sum(not h[y].intersection(rows[i]) for h in hist)
        out[x, y] = 2 * F(matches, len(hist)), F(gap_x + gap_y, len(hist))
    return out


def random_alignments(rows, rng, count):
    singleton = tuple((r,) for r in chain.from_iterable(rows))
    samples = [singleton]
    for _ in range(count):
        buckets = {}
        for row in rows:
            slots = sorted(rng.sample(range(max(map(len, rows)) + 2), len(row)))
            for x, slot in zip(row, slots, strict=True):
                buckets.setdefault(slot, []).append(x)
        samples.append(tuple(tuple(sorted(buckets[j])) for j in sorted(buckets)))
    return samples


def make_rows(lengths):
    begin = 0
    rows = []
    for size in lengths:
        rows.append(tuple(range(begin, begin + size)))
        begin += size
    return tuple(rows)


def check_equivalence(rows, terms, threshold, workers=1, initial=None):
    serial = sequential_anneal(rows, terms, threshold, initial)
    blocks, trace, widths = parallel_anneal(rows, terms, threshold, workers, initial)
    assert (blocks, trace) == serial
    assert sum(widths) == len(trace)
    return blocks, trace, widths


def main():
    rng = Random(171)
    counts = {"parallel_serial_traces": 0, "nontrivial_batches": 0}
    for sizes in ((2, 2), (2, 2, 2), (2, 3, 2), (3, 3, 3), (3, 1, 3, 2)):
        rows = make_rows(sizes)
        for _ in range(40):
            terms = posterior_terms(rows, random_alignments(rows, rng, 12))
            maxstep = {k: (n - d, 1) for k, (n, d) in terms.items()}
            for weights, threshold in ((terms, F(1)), (terms, F(1, 3)),
                                       (maxstep, F(1, 20))):
                _, _, widths = check_equivalence(rows, weights, threshold)
                counts["parallel_serial_traces"] += 1
                counts["nontrivial_batches"] += sum(w > 1 for w in widths)

    # Independent anchored diagonals have exact width n in one round.
    anchors = {}
    for l in (2, 4, 8, 16, 32):
        rows = make_rows((l, l))
        aligned = tuple(zip(*rows, strict=True))
        null = tuple((x,) for row in rows for x in row)
        terms = posterior_terms(rows, [aligned] * 9 + [null])
        _, _, widths = check_equivalence(rows, terms, F(1), workers=2 if l == 8 else 1)
        assert widths == (l,)
        anchors[str(l)] = list(widths)
    counts["independent_diagonal_widths"] = anchors

    # All proper subsets of the disjoint circular merges are feasible,
    # while their full set forms a quotient cycle.
    checks = 0
    for b in range(2, 10):
        rows = make_rows((2,) * b)
        blocks = tuple((x,) for row in rows for x in row)
        pairs = tuple(((rows[i][0],), (rows[(i - 1) % b][1],)) for i in range(b))
        dag = quotient(rows, blocks)
        reach = dict(reachable((dag, u)) for u in blocks)
        samples = [contract(blocks, pairs[:i] + pairs[i + 1:]) for i in range(b)]
        terms = posterior_terms(rows, samples)
        # Supports coherent one-column marginals with high pair scores even
        # though the full batch is invalid.
        assert all(score(terms, x, y) == b - 1 for x, y in pairs)
        for include in product((False, True), repeat=b):
            batch = tuple(move for move, keep in zip(pairs, include, strict=True) if keep)
            expected = not all(include)
            assert acyclic(batch_graph(batch, reach)) == expected
            assert acyclic(quotient(rows, contract(blocks, batch))) == expected
            checks += 1
        check_equivalence(rows, terms, 1)
    counts["coherent_cycle_subsets"] = checks

    for n in range(3, 16):
        rows = make_rows((1,) * n)
        u = tuple(F(99, 100) - F(i, 10 * n) for i in range(n))
        terms = {(i, j): (2 * u[i] * u[j], 2 * (1 - u[i] * u[j]))
                 for i, j in combinations(range(n), 2)}
        _, trace, widths = check_equivalence(rows, terms, F(1))
        assert widths == (1,) * (n - 1)
        assert trace == tuple((tuple(range(i)), (i,)) for i in range(1, n))
    counts["serial_growth_fixtures"] = 13

    # Zero-gap certain matches belong to the top infinity level.
    rows = make_rows((3, 3))
    anchor = tuple(zip(*rows, strict=True))
    terms = posterior_terms(rows, [anchor])
    _, _, widths = check_equivalence(rows, terms, F(1))
    assert widths == (3,)
    counts["infinite_weight_batch"] = widths[0]
    print(json.dumps(counts, indent=2))


if __name__ == "__main__":
    main()
