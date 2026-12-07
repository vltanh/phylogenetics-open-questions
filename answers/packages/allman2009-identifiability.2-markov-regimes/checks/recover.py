"""Exact population reconstruction for the finite Markov regime model."""

from fractions import Fraction
from itertools import combinations, product

from sympy import Matrix, Rational, diag, ones


def words(alphabet, length):
    return tuple(product(range(alphabet), repeat=length))


def advance(context, symbol):
    return (*context[1:], symbol)


def rectangles(context, alphabet):
    output, suffix = context[-1], context[:-1]
    for first, second in combinations(range(alphabet), 2):
        for offset in range(1, alphabet):
            yield (first, *suffix), (second, *suffix), output, (output + offset) % alphabet


def observed_blocks(law, alphabet, memory, width):
    labels = words(alphabet, width)
    contexts = words(alphabet, memory)
    short = {}
    for word, value in law.items():
        short[word[:-1]] = short.get(word[:-1], 0) + value
    window = {
        h: Matrix([[short[u + h + v] for v in labels] for u in labels])
        for h in contexts
    }
    extended = {
        (h, y): Matrix([[law[u + h + (y,) + v] for v in labels] for u in labels])
        for h in contexts for y in range(alphabet)
    }
    return labels, contexts, window, extended


def select_bases(window, extended, size):
    bases = {}
    for h, matrix in window.items():
        columns = matrix.rref()[1]
        if len(columns) != size:
            raise ValueError("An observed block has the wrong regime rank")
        rows = matrix[:, columns].T.rref()[1]
        bases[h] = (rows, columns, matrix.extract(rows, columns).inv())
    return bases, {
        (h, y): bases[h][2] * matrix.extract(bases[h][0], bases[advance(h, y)][1])
        for (h, y), matrix in extended.items()
    }


def local_labels(contexts, alphabet, window, bases, edge, size):
    eigenvectors = {}
    for v in contexts:
        for h, other, y, alternate in rectangles(v, alphabet):
            cycle = edge[h, y].inv() * edge[h, alternate] * edge[other, alternate].inv() * edge[other, y]
            eigenspaces = cycle.eigenvects()
            if len(eigenspaces) == size:
                break
        else:
            raise ValueError(f"No separating cross ratio at context {v}")
        vectors = Matrix.hstack(*(space[0] for _, _, space in eigenspaces))
        rows, _, inverse = bases[v]
        total = inverse * window[v][rows, :] * ones(window[v].cols, 1)
        eigenvectors[v] = vectors * diag(*(vectors.inv() * total))
    return eigenvectors


def normalize_edge(block):
    """Column-scale an invertible block to have unit row sums."""
    return block * diag(*(block.inv() * ones(block.rows, 1)))


def path_product(edge, initial, word, size):
    result = Matrix.eye(size)
    h = initial
    for y in word:
        result *= edge[h, y]
        h = advance(h, y)
    return result


def recover(law, regimes, alphabet, memory, width):
    """Return A, emission vectors and context-initial rows up to one permutation."""
    if (any(type(n) is not int for n in (regimes, alphabet, memory, width))
            or regimes < 1 or alphabet < 2 or memory < 1 or width < 0):
        raise ValueError("Invalid regime count, alphabet, memory, or block width")
    length = memory + 2 * width + 1
    if len(law) != alphabet**length or any(
        not isinstance(word, tuple) or len(word) != length or
        any(type(symbol) is not int or not 0 <= symbol < alphabet for symbol in word)
        for word in law
    ):
        raise ValueError("The data must cover every word in the observation window")
    if any(not isinstance(value, (int, Fraction, Rational)) or value < 0 for value in law.values()):
        raise ValueError("Observation probabilities must be nonnegative rational numbers")
    law = {word: Rational(value) for word, value in law.items()}
    if sum(law.values()) != 1:
        raise ValueError("Observation probabilities must sum to one")
    labels, contexts, window, extended = observed_blocks(law, alphabet, memory, width)
    bases, edge = select_bases(window, extended, regimes)
    if any(block.det() == 0 for block in edge.values()):
        raise ValueError("An observable transition block is singular")
    vectors = local_labels(contexts, alphabet, window, bases, edge, regimes)
    local = {
        (h, y): vectors[h].inv() * matrix * vectors[advance(h, y)]
        for (h, y), matrix in edge.items()
    }
    normalized = {index: normalize_edge(block) for index, block in local.items()}
    reference = contexts[0]
    paths = {v: path_product(normalized, reference, v, regimes) for v in contexts}
    align = {v: paths[v].inv() * paths[reference] for v in contexts}
    aligned = {
        (h, y): align[h].inv() * block * align[advance(h, y)]
        for (h, y), block in local.items()
    }
    transition = sum((aligned[reference, y] for y in range(alphabet)), Matrix.zeros(regimes))
    inverse = transition.inv()
    emissions = {}
    for index, block in aligned.items():
        diagonal = inverse * block
        if not diagonal.is_diagonal():
            raise ValueError("Aligned emission block is not diagonal")
        emissions[index] = tuple(diagonal.diagonal())
    prefixes = {h: window[h][:, bases[h][1]] * vectors[h] * align[h] for h in contexts}
    initial = {}
    padding = (0,) * width
    for h in contexts:
        prefix = h + padding
        u, endpoint = prefix[:width], prefix[width:]
        row = prefixes[endpoint][labels.index(u), :]
        initial[h] = row * path_product(aligned, h, padding, regimes).inv()
    if any(x.is_nonnegative is not True for x in transition) or transition * ones(regimes, 1) != ones(regimes, 1):
        raise ValueError("Recovered transition is not stochastic")
    for h in contexts:
        for i in range(regimes):
            row = [emissions[h, y][i] for y in range(alphabet)]
            if any(x.is_nonnegative is not True for x in row) or sum(row) != 1:
                raise ValueError("Recovered emission is not stochastic")
    if any(x.is_nonnegative is not True for row in initial.values() for x in row) or (
        sum(sum(row) for row in initial.values()) != 1
    ):
        raise ValueError("Recovered initial law is not stochastic")
    return transition, emissions, initial
