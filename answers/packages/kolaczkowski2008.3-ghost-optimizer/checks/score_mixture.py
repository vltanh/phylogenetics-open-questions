"""Independently score a mixture of fully specified ordinary JC trees."""

from collections import Counter
from itertools import zip_longest
from math import exp, log, prod
from pathlib import Path
import re
import sys


def fasta(path):
    source = Path(path).read_text().splitlines()
    if len(source) % 2 or any(not name.startswith('>') for name in source[::2]):
        raise ValueError('Expected one sequence line per FASTA record')
    return [name[1:] for name in source[::2]], source[1::2]


def parse(tree, order):
    tokens = iter(re.findall(r'[^(),:;\s]+|[(),:;]', tree))

    def subtree(token):
        if token != '(':
            node = order.index(token)
            token = next(tokens)
        else:
            node = []
            while True:
                child, token = subtree(next(tokens))
                node.append(child)
                if token == ')':
                    break
                if token != ',':
                    raise ValueError('Expected comma in Newick child list')
            token = next(tokens)
        if token != ':':
            return (node, 0.0), token
        length = float(next(tokens))
        return (node, exp(-4 * length / 3)), next(tokens)

    result, punctuation = subtree(next(tokens))
    if punctuation != ';':
        raise ValueError('Expected semicolon at the root')
    return result


def site_probability(root, pattern):
    def likelihood(node):
        descendants, retention = node
        if isinstance(descendants, int):
            vector = [float(pattern[descendants] == state) for state in 'ACGT']
        else:
            vector = [prod(state_values) for state_values in zip(*(likelihood(child) for child in descendants))]
        if node is root:
            return vector
        uniform = sum(vector) * (1 - retention) / 4
        return [uniform + retention * value for value in vector]

    return sum(likelihood(root)) / 4


def score(alignment, trees, weights):
    names, rows = fasta(alignment)
    patterns = Counter(zip_longest(*rows))
    parsed = [parse(tree, names) for tree in Path(trees).read_text().splitlines() if tree.strip()]
    if len(parsed) != len(weights) or abs(sum(weights) - 1) > 1e-9:
        raise ValueError('One normalized weight is required per tree')
    return sum(count * log(sum(weight * site_probability(tree, pattern)
                               for tree, weight in zip(parsed, weights)))
               for pattern, count in patterns.items())


if __name__ == '__main__':
    print(f'{score(sys.argv[1], sys.argv[2], list(map(float, sys.argv[3:]))):.8f}')
