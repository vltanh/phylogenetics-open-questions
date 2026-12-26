#!/usr/bin/env python3
"""Independent exact checks from tree transitions and cut partitions."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod
from solve import solve


def all_edges(tree, edges=None):
    edges = [] if edges is None else edges
    if isinstance(tree, tuple):
        for child in tree:
            edges.append((tree, child))
            all_edges(child, edges)
    return edges


def pruning(tree, pattern, pi, retention):
    alphabet = tuple(pi)
    def descend(v):
        if not isinstance(v, tuple):
            return {a: F(pattern[v] is None or pattern[v] == a) for a in alphabet}
        answer = {a: F(1) for a in alphabet}
        for child in v:
            child_values = descend(child)
            theta = retention[(v, child)]
            for a in alphabet:
                answer[a] *= sum((theta * F(a == b) + (1-theta) * pi[b]) *
                                 child_values[b] for b in alphabet)
        return answer
    values = descend(tree)
    return sum(pi[a] * values[a] for a in alphabet)


def cut_mass(tree, pattern, pi, kept):
    edges = all_edges(tree)
    parent = {v: v for edge in edges for v in edge}
    def find(v):
        while parent[v] != v:
            v = parent[v]
        return v
    for edge, keep in zip(edges, kept):
        if keep:
            u, v = map(find, edge)
            parent[u] = v
    forced = {}
    for leaf, state in enumerate(pattern):
        if state is None:
            continue
        component = find(leaf)
        if component in forced and forced[component] != state:
            return F(0)
        forced[component] = state
    return prod((pi[a] for a in forced.values()), start=F(1))


def cut_mixture(tree, pattern, pi, retention):
    edges = all_edges(tree)
    result = F(0)
    for kept in product((0, 1), repeat=len(edges)):
        weight = prod((retention[e] if k else 1-retention[e]
                       for e, k in zip(edges, kept)), start=F(1))
        result += weight * cut_mass(tree, pattern, pi, kept)
    return result


def best_alignment(tree, words, pi):
    """Independent all-column alignment DP, allowing every nonempty row subset.

    Its column score is obtained by enumerating every tree cut, so this checks
    the unrestricted alignment optimum, not merely monotypic alignments.
    """
    words = tuple(words)
    lengths = tuple(map(len, words))
    edges = all_edges(tree)
    @lru_cache(None)
    def column(pattern):
        return max(cut_mass(tree, pattern, pi, mask)
                   for mask in product((0, 1), repeat=len(edges)))
    @lru_cache(None)
    def dp(pos):
        if pos == lengths:
            return F(1)
        active = [i for i, j in enumerate(pos) if j < lengths[i]]
        best = F(0)
        for mask in range(1, 1 << len(active)):
            chosen = {active[k] for k in range(len(active)) if mask >> k & 1}
            pattern = tuple(words[i][j] if i in chosen else None for i, j in enumerate(pos))
            nxt = tuple(j + int(i in chosen) for i, j in enumerate(pos))
            best = max(best, column(pattern) * dp(nxt))
        return best
    return dp((0,) * len(words))


def main():
    mixture_cases = 0
    profiles = [((0, 1), {'A': F(1, 2), 'C': F(1, 2)}),
                ((0, (1, 2)), {'A': F(1, 2), 'C': F(1, 3), 'G': F(1, 6)}),
                (((0, 1), (2, 3)), {'A': F(3, 4), 'C': F(1, 4)})]
    for tree, pi in profiles:
        edges = all_edges(tree)
        n = max(v for e in edges for v in e if not isinstance(v, tuple)) + 1
        for profile in (F(0), F(1), F(2, 3)):
            retention = {e: profile for e in edges}
            for pattern in product((None,) + tuple(pi), repeat=n):
                a = pruning(tree, pattern, pi, retention)
                b = cut_mixture(tree, pattern, pi, retention)
                upper = prod((pi[x] for x in set(pattern) - {None}), start=F(1))
                assert a == b and 0 <= a <= upper, (tree, pattern, a, b, upper)
                mixture_cases += 1

    # All binary two-string inputs up to length two; selected three- and
    # four-string inputs exercise several topology choices and missing states.
    binary_words = ['', 'A', 'C', 'AA', 'AC', 'CA', 'CC']
    batches = [((0, 1), list(product(binary_words, repeat=2)),
                {'A': F(1, 2), 'C': F(1, 2)}),
               ((0, (1, 2)), [('AC', 'CA', 'AA'), ('AA', 'AC', 'CC'),
                              ('', 'AC', 'CA'), ('AC', 'AC', 'AC')],
                {'A': F(3, 4), 'C': F(1, 4)})]
    quartets = [('A', 'A', 'C', 'C'), ('AC', 'CA', 'AA', 'CC'),
                ('AC', 'C', 'CA', ''), ('', '', '', '')]
    for tree in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))):
        batches.append((tree, quartets, {'A': F(3, 4), 'C': F(1, 4)}))
    alignment_cases = 0
    for tree, inputs, pi in batches:
        for words in inputs:
            answer = solve(words, pi)
            expected = F(answer['optimal_likelihood'])
            assert best_alignment(tree, words, pi) == expected
            zero = {e: F(1) for e in all_edges(tree)}
            attained = prod((pruning(tree, col, pi, zero)
                             for col in zip(*answer['alignment'])), start=F(1))
            assert attained == expected
            alignment_cases += 1

    # Exhaustive word search separates shortest and highest-weight witnesses.
    inputs = ('AAC', 'CAA')
    pi = {'A': F(3, 4), 'C': F(1, 4)}
    def is_subsequence(x, word):
        it = iter(word)
        return all(any(a == b for b in it) for a in x)
    common = [w for length in range(7) for w in product('AC', repeat=length)
              if all(is_subsequence(x, w) for x in inputs)]
    weight = lambda w: prod((pi[a] for a in w), start=F(1))
    assert min(map(len, common)) == 4
    assert max(weight(w) for w in common if len(w) == 4) == F(9, 256)
    assert max(map(weight, common)) == F(81, 1024)
    answer = solve(inputs, pi)
    assert answer['supersequence'] == list('AACAA')
    assert F(answer['optimal_likelihood']) == F(81, 1024)

    # K80 eigenbasis certificate gives an exact transition matrix at log(2)/4.
    import sympy as s
    Q = s.Matrix([[-7,1,5,1],[1,-7,1,5],[5,1,-7,1],[1,5,1,-7]])
    H = s.Matrix([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]])
    eig = H.inv() * Q * H
    assert eig == s.diag(0,-4,-12,-12)
    P = H * s.diag(1,s.Rational(1,2),s.Rational(1,8),s.Rational(1,8)) * H.inv()
    assert P[0,2] == s.Rational(5,16)
    assert P[0,2]/4 == s.Rational(5,64) > s.Rational(1,16)
    print(f'Passed {mixture_cases} exact pruning/cut-mixture comparisons and column bounds; '
          f'{alignment_cases} unrestricted alignment optimizations across three quartet topologies; '
          'exhaustive nonuniform length example; exact K80 spectral counterexample.')


if __name__ == '__main__':
    main()
