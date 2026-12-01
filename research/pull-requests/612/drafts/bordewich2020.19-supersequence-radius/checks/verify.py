"""Exhaustive finite oracles independent of the branching rule."""
from itertools import product
from solver import search, insertions, shortest, subsequence


def binary(n):
    return [''.join(w) for size in range(n + 1) for w in product('ab', repeat=size)]


def mask(inputs, text):
    return sum(1 << i for i, w in enumerate(inputs) if subsequence(w, text))


def verify():
    inputs = binary(3)
    texts = binary(6)
    # The alternating word ababab covers every binary word of length three.
    # Propagate exact optimum lengths from covered families to their subfamilies.
    size = 1 << len(inputs)
    best = [7] * size
    for text in texts:
        idx = mask(inputs, text)
        best[idx] = min(best[idx], len(text))
    for bit in range(len(inputs)):
        for subset in range(size):
            if not subset >> bit & 1:
                best[subset] = min(best[subset], best[subset | (1 << bit)])
    decisions = 0
    for subset, bound in enumerate(best):
        words = [w for i, w in enumerate(inputs) if subset >> i & 1]
        for cap in (bound - 1, bound):
            witness = search(words, cap)
            assert (witness is not None) == (cap == bound), (words, cap, bound)
            if witness is not None:
                assert len(witness) <= cap and mask(inputs, witness) & subset == subset
            decisions += 1
    embeddings = 0
    for text in binary(7):
        small = [w for w in binary(4) if subsequence(w, text)]
        for w in small:
            for t in small:
                if subsequence(t, w):
                    continue
                opts = list(insertions(w, t, len(text)))
                assert len(opts) <= len(text) - len(t) + 1
                assert all(len(v) == len(w) + 1 and subsequence(w, v) for v in opts)
                assert any(subsequence(v, text) for v in opts), (w, t, text)
                embeddings += 1
    for k in range(16):
        w = 'a' * k
        opts = list(insertions(w, 'b', k + 1))
        assert len(set(opts)) == k + 1
    sample = ['αβγ', 'βγδ', 'γα']
    assert len(shortest(sample)) == 5
    print(f'{size} families, {decisions} budget decisions, {embeddings} embedding triples, tight examples 0..15, and Unicode optimum passed')


if __name__ == '__main__':
    verify()
