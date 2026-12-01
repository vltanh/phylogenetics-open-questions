#!/usr/bin/env python3
"""Exact weighted-common-supersequence dynamic program.

This is the established prefix-state dynamic program, applied to the exact
phylogenetic objective proved in the paper. It is exponential in the number
of sequences, and is a small-instance reference solver, not a new SCS method.
"""
from fractions import Fraction
from functools import lru_cache
import argparse
import json
from pathlib import Path


def solve(sequences, composition):
    words = tuple(tuple(w) for w in sequences)
    if not words:
        raise ValueError('at least one sequence is required')
    pi = {str(a): Fraction(p) for a, p in composition.items()}
    if not pi or any(p <= 0 for p in pi.values()) or sum(pi.values()) != 1:
        raise ValueError('composition must be a strictly positive probability vector')
    if any(a not in pi for w in words for a in w):
        raise ValueError('an input symbol is absent from the alphabet')
    lengths = tuple(map(len, words))

    @lru_cache(None)
    def value(position):
        if position == lengths:
            return Fraction(1), ()
        heads = sorted({words[i][j] for i, j in enumerate(position) if j < lengths[i]})
        candidates = []
        for a in heads:
            nxt = tuple(j + int(j < lengths[i] and words[i][j] == a)
                        for i, j in enumerate(position))
            tail_value, tail_word = value(nxt)
            candidates.append((pi[a] * tail_value, (a,) + tail_word))
        best_value = max(v for v, _ in candidates)
        # A deterministic tie break, with shorter witnesses preferred.
        best_word = min((w for v, w in candidates if v == best_value), key=lambda w: (len(w), w))
        return best_value, best_word

    best, witness = value((0,) * len(words))
    position = [0] * len(words)
    alignment = [[] for _ in words]
    for a in witness:
        for i, w in enumerate(words):
            if position[i] < len(w) and w[position[i]] == a:
                alignment[i].append(a)
                position[i] += 1
            else:
                alignment[i].append(None)
    assert tuple(position) == lengths
    assert all(tuple(a for a in row if a is not None) == w for row, w in zip(alignment, words))
    return {'supersequence': list(witness), 'alignment': alignment,
            'optimal_likelihood': str(best), 'length': len(witness),
            'visited_states': value.cache_info().currsize,
            'state_space_bound': __import__('math').prod(n + 1 for n in lengths),
            'interpretation': 'same global optimum on every tree; all shared edges may be zero'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    args = parser.parse_args()
    payload = json.loads(args.input.read_text())
    result = solve(payload['sequences'], payload['composition'])
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
