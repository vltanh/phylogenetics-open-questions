#!/usr/bin/env python3
"""Independent exact checks; no Lean compilation is performed."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
import argparse, hashlib, json, random, re, sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'code'))
from sparse_septets import key, support, ROWS, local_twice, sparse_septets, alignment_sextets


def literal_twice(a, b, weights):
    # Directly replay equation (2) on all 6*24 label orders. This does not
    # use the implementation's precomputed coefficient rows.
    low = None
    for x,y,z in permutations(a):
        for d,e,f,g in permutations(b):
            def w(l,r): return weights.get(key(l,r), 0)
            value = (w((x,y,z),(d,e,f)) - w((x,y,g),(d,e,f))
                     + w((x,y,g),(z,d,e)) - w((x,f,g),(z,d,e))
                     + w((x,f,g),(y,z,d)) - w((e,f,g),(y,z,d))
                     + w((e,f,g),(x,y,z)))
            low = value if low is None else min(low, value)
    return max(0, low)


def all_keys(taxa):
    for six in combinations(taxa,6):
        for a in combinations(six,3):
            if six[0] in a:
                yield key(a, (x for x in six if x not in a))


def source_rows(path):
    text = path.read_text()
    result = []
    for ex in re.findall(r'dTemp\s*=\s*([^;]+);', text):
        row = Counter()
        for sign, digits in re.findall(r'([+-]?)\s*w(\d{6})', ex):
            k = key((int(x)-1 for x in digits[:3]), (int(x)-1 for x in digits[3:]))
            row[k] += -1 if sign == '-' else 1
        if row:
            result.append(tuple(sorted((k,v) for k,v in row.items() if v)))
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--original-minseptet', type=Path)
    args = parser.parse_args()
    report = {'row_count': len(ROWS)}
    digest = hashlib.sha256(json.dumps(ROWS, separators=(',',':')).encode()).hexdigest()
    assert digest == '34e7aaf084decd3b1d2b09debd1215df152c5087691400f5185185c17ae235a1'
    report['coefficient_rows_sha256'] = digest
    if args.original_minseptet:
        original = source_rows(args.original_minseptet)
        assert len(original) == 72 and set(original) == set(ROWS)
        report['original_source_rows_matched'] = len(original)
        report['original_source_sha256'] = hashlib.sha256(args.original_minseptet.read_bytes()).hexdigest()
    else:
        report['original_source_replayed'] = False

    # Arbitrary rational star weights, including ties and zeros.
    stars = 0
    for q in product(range(4), repeat=4):
        w = {key((0,1,2), tuple(x for x in range(3,7) if x != i+3)): Fraction(q[i],3)
             for i in range(4) if q[i]}
        expected = sum(sorted(Fraction(x,3) for x in q)[:2])
        assert local_twice((0,1,2),(3,4,5,6),w) == expected
        assert literal_twice((0,1,2),(3,4,5,6),w) == expected
        stars += 1
    report['star_family_cases'] = stars

    sequences = {0:'AAA',1:'AAA',2:'AAA',3:'GCC',4:'CGC',5:'CCG',6:'CCC'}
    weights = alignment_sextets(sequences)
    assert len(weights) == 3
    assert all(6 in support(k) for k in weights)
    assert all(weights.get(k,0) == 0 for k in all_keys(range(6)))
    assert local_twice((0,1,2),(3,4,5,6),weights) == 1
    out = dict(sparse_septets(range(7),weights))
    assert out == {((0,1,2),(3,4,5,6)): 1}
    assert Fraction(next(iter(out.values())),2*3) == Fraction(1,6)
    report['dna_counterexample_normalized_weight'] = '1/6'
    report['dna_counterexample_nonzero_sextets'] = len(weights)

    # Dense constant weights prove that positive-output cardinality really
    # can be 35*C(n,7); zero input and undersized inputs are also exercised.
    dense_outputs = 0
    for n in range(6,10):
        keys = list(all_keys(range(n)))
        assert not list(sparse_septets(range(n), {}))
        dense = dict(sparse_septets(range(n), {k:2 for k in keys}))
        import math
        assert len(dense) == 35 * math.comb(n,7) if n >= 7 else len(dense) == 0
        assert all(z == 2 for z in dense.values())
        dense_outputs += len(dense)
    report['dense_positive_outputs'] = dense_outputs

    rng = random.Random(20261129)
    comparisons = candidates = candidate_visits = 0
    for n in (7,8,9):
        keys = list(all_keys(range(n)))
        for mode in range(4):
            if mode == 0:
                chosen = rng.sample(keys, min(3,len(keys)))
                w = {k:rng.randrange(1,8) for k in chosen}
            elif mode == 1:
                w = {k:rng.randrange(1,8) for k in keys if rng.randrange(3) == 0}
            elif mode == 2:
                w = {k:rng.randrange(1,8) for k in keys}
            else:
                seq = {t:''.join(rng.choice('ACGT') for _ in range(11)) for t in range(n)}
                w = alignment_sextets(seq)
            active = {support(k) for k,v in w.items() if v}
            generated = [(s, x, tuple(sorted(s+(x,)))) for s in active
                         for x in range(n) if x not in s]
            assert len(generated) == len(active)*(n-6)
            owners = Counter(q for s,x,q in generated
                             if s == min(t for t in combinations(q,6) if t in active))
            assert set(owners) == {q for s,x,q in generated}
            assert all(c == 1 for c in owners.values())
            candidate_visits += len(generated)
            candidates += len(owners)
            actual = dict(sparse_septets(range(n),w))
            expected = {}
            for seven in combinations(range(n),7):
                for a in combinations(seven,3):
                    b = tuple(x for x in seven if x not in a)
                    z = literal_twice(a,b,w)
                    if z > 0: expected[a,b] = z
                    comparisons += 1
            assert actual == expected
            # Input order cannot alter the table or cause duplicate yields.
            assert dict(sparse_septets(reversed(range(n)),w)) == actual
    report.update(literal_formula_comparisons=comparisons,
                  candidate_supports_processed=candidates,
                  candidate_generation_visits=candidate_visits)
    print(json.dumps(report,indent=2,sort_keys=True))

if __name__ == '__main__':
    main()
