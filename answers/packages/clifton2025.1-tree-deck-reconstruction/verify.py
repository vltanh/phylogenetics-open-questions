#!/usr/bin/env python3
"""Enumerate exact leaf-induced decks by root products, with a literal-subset cross-check."""
from argparse import ArgumentParser
from collections import Counter
from math import comb
from pathlib import Path
import numpy as np


def pairing(x, y):
    a, b = sorted((x, y))
    return b * b + a + (a if a == b else 0) + 1


def enumerate_shapes(n):
    layers = [[], [0]]
    children, codes = [None], [0]
    for m in range(2, n + 1):
        group = []
        for i in range(1, m // 2 + 1):
            for a in layers[i]:
                for b in layers[m - i]:
                    if 2 * i == m and codes[b] < codes[a]:
                        continue
                    group.append(len(children))
                    children.append((a, b))
                    codes.append(pairing(codes[a], codes[b]) if m <= n // 2 else 0)
        layers.append(group)
    return layers, children


def frequencies(layers, children, k):
    columns = layers[k][-1] + 1
    pa, pb = np.array(children[1:columns], dtype=np.intp).T
    different = pa != pb
    result = np.zeros((len(children), columns), dtype=np.uint32)
    result[0, 0] = 1
    for h, (a, b) in enumerate(children[1:], 1):
        left, right = result[a], result[b]
        result[h] = left + right
        result[h, 1:] += left[pa] * right[pb] + different * left[pb] * right[pa]
    return result


def literal_check(layers, children, result, limit):
    """Each bit names one original leaf. Unary nodes disappear after restriction."""
    size = {h: n for n, hosts in enumerate(layers) for h in hosts}
    index = {frozenset(pair): h for h, pair in enumerate(children) if pair is not None}

    def restriction(host, mask):
        if not mask:
            return None
        if host == 0:
            return 0
        left, right = children[host]
        width = size[left]
        x = restriction(left, mask % (1 << width))
        y = restriction(right, mask >> width)
        if x is None or y is None:
            return x if y is None else y
        return index[frozenset((x, y))]

    for n in range(1, min(limit, len(layers) - 1) + 1):
        for host in layers[n]:
            values = Counter(restriction(host, mask) for mask in range(1, 1 << n))
            for key in range(min(len(result[host]), layers[n][-1] + 1)):
                assert values[key] == result[host, key], (host, key)


def duplicate(rows):
    seen = {}
    for idx, row in enumerate(rows):
        key = row.tobytes()
        if key in seen:
            return seen[key], idx
        seen[key] = idx
    return None


def classifier(rows, targets, ids, required, chunks):
    if len(ids) == 1:
        return f'(.tag {ids[0]})'
    best = None
    # Split as evenly as possible. Every test uses a card of exactly the sample size.
    view = rows[ids]
    for col in range(rows.shape[1]):
        values, counts = np.unique(view[:, col], return_counts=True)
        if len(values) < 2:
            continue
        cuts = np.cumsum(counts)[:-1]
        ix = int(np.abs(2 * cuts - len(ids)).argmin())
        score = abs(2 * int(cuts[ix]) - len(ids))
        if best is None or score < best[0]:
            best = score, col, int(values[ix + 1])
        if score <= len(ids) % 2:
            break
    _, col, bound = best
    required.add(targets[col])
    mask = view[:, col] < bound
    left = classifier(rows, targets, ids[mask], required, chunks)
    right = classifier(rows, targets, ids[~mask], required, chunks)
    expr = f'(.test s{targets[col]} {bound} {left} {right})'
    if len(expr) > 400:
        name = 'branch' + str(len(chunks))
        chunks.append(f'def {name} : Key := {expr}')
        return name
    return expr



def check_structural_bounds(layers, children, counts, maxk):
    size = {h: n for n, hosts in enumerate(layers) for h in hosts}
    spines = {layers[2][0]}
    for h, pair in enumerate(children):
        if pair is None:
            continue
        a, b = pair
        if (size[a] <= 2 and b in spines) or (size[b] <= 2 and a in spines):
            spines.add(h)
    for n in range(4, len(layers)):
        hosts = layers[n]
        target = (2*n + 5) // 3
        spine_ids = [h - hosts[0] for h in hosts if h in spines]
        for k in range(1, min(n, maxk) + 1):
            first, last = layers[k][0], layers[k][-1]
            rows = counts[hosts[0]:hosts[-1]+1, first:last+1]
            assert np.all(rows.sum(axis=1) == comb(n, k))
            ordinary = rows > 0
            assert (duplicate(ordinary[spine_ids]) is None) == (k >= target)
            keys = [r.tobytes() for r in ordinary]
            groups = Counter(keys)
            omitted = n - k
            for h, key in zip(hosts, keys):
                a, b = sorted(size[x] for x in children[h])
                if a >= omitted + 2 and (a == b or a + omitted < b):
                    assert groups[key] == 1, (n, k, h)


def write_certificates(out, children, entries, required, chunks, layers):
    def include(h):
        if h in used:
            return
        used.add(h)
        if children[h]:
            for child in children[h]:
                include(child)
    used = set()
    for h in required:
        include(h)
    prefix = ('module\npublic import Finite\n@[expose] public section\n'
              'namespace TreeReconstruction.Finite.Data\nopen LeafGrowth\n')
    data = [prefix, '/- Generated by verify.py from canonically enumerated shapes. -/']
    for h in sorted(used):
        shape = '.leaf' if h == 0 else '.node s%d s%d' % children[h]
        data.append(f'def s{h} : Tree := {shape}')
    data.extend(chunks)
    for n, m, k, key, _, _ in entries:
        data.append(f'def key{n}{int(m)} : Key := {key}')
    data.append('end TreeReconstruction.Finite.Data\n')
    (out / 'FiniteData.lean').write_text('\n'.join(data))
    for n in sorted({e[0] for e in entries}):
        lines = ['module', 'public import '+('FiniteData' if n == 4 else f'Order{n-1}'),
                 *(['public import FiniteSlices'] if n >= 15 else []), '@[expose] public section',
                 'namespace TreeReconstruction.Finite', 'open Data',
                 'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000']
        for _, m, k, _, a, b in (e for e in entries if e[0] == n):
            flag = str(m).lower()
            key = f'key{n}{int(m)}'
            if n >= 15:
                leaves = []
                size = len(layers[n])
                width = 512
                for start in range(0, size, width):
                    length = min(width, size - start)
                    name = f'block{n}_{int(m)}_{start}'
                    lines.append(f'private theorem {name} : Slice {n} {start} {length} {flag} {key} := by decide +kernel')
                    leaves.append(name)
                while len(leaves) > 1:
                    leaves = [f'(join_slices {leaves[i]} {leaves[i+1]})' if i+1 < len(leaves) else leaves[i]
                              for i in range(0, len(leaves), 2)]
                upper = f'check_slices (c:={key}) (total:={size}) (by decide +kernel) (by decide +kernel) {leaves[0]}'
            else:
                upper = f'check_upper (c:={key}) (by decide +kernel)'
            lines.extend((f'theorem exact{n}{int(m)} : Exact {flag} {n} {k} := by',
                          '  constructor',
                          f'  · exact {upper}',
                          f'  · exact fun i hi=>check_lower (k:={k-1}) (A:=s{a}) (B:=s{b})',
                          '        (by decide +kernel) (by decide) i (by omega)'))
        lines.append('end TreeReconstruction.Finite\n')
        (out / f'Order{n}.lean').write_text('\n'.join(lines))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--max-n', type=int, default=16, choices=range(4, 17))
    parser.add_argument('--write-certificates', type=int, metavar='THROUGH_ORDER')
    args = parser.parse_args()
    nmax = args.max_n
    layers, children = enumerate_shapes(nmax)
    maxk = min(nmax, 12)
    counts = frequencies(layers, children, maxk)
    literal_check(layers, children, counts, 8)
    check_structural_bounds(layers, children, counts, maxk)
    expected = [(4,4), (5,4), (5,4), (6,4), (7,5), (8,6), (8,6),
                (10,6), (10,6), (10,6), (11,7), (12,7), (12,9)]
    entries, needed, chunks = [], set(), []
    print('n  shapes  R(n)  R_m(n)')
    for n in range(4, nmax + 1):
        hosts = layers[n]
        answers = []
        for m in [False, True]:
            previous = None
            for k in range(1, min(maxk, n) + 1):
                targets = layers[k]
                rows = counts[hosts[0]:hosts[-1]+1, targets[0]:targets[-1]+1]
                if not m:
                    rows = rows > 0
                collision = duplicate(rows)
                if collision is None:
                    break
                previous = collision
            else:
                raise ValueError(f'no separation up to {maxk} for order {n}, multiplicities {m}')
            answers.append(k)
            if args.write_certificates and n <= args.write_certificates:
                key = classifier(rows, targets, np.arange(len(hosts)), needed, chunks)
                a, b = (hosts[i] for i in previous)
                needed.update((a, b))
                entries.append((n, m, k, key, a, b))
        assert tuple(answers) == expected[n-4], (n, answers)
        print(f'{n:2} {len(hosts):7} {answers[0]:4} {answers[1]:7}', flush=True)
    if entries:
        write_certificates(Path(__file__).parent, children, entries, needed, chunks, layers)


if __name__ == '__main__':
    main()
