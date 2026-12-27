"""Exact population tests in an orthogonal stationary basis with constant first mode."""
from fractions import Fraction
from itertools import combinations, product
from math import prod

SPLITS = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))


def moment(table, basis, taxa, modes):
    return sum(probability * prod(basis[h][pattern[t]] for t, h in zip(taxa, modes))
               for pattern, probability in table.items())


def basis_norms(pi, basis):
    return tuple(sum(p * v**2 for p, v in zip(pi, mode)) for mode in basis)


def pair_moments(table, pi, basis, a, b):
    return tuple(moment(table, basis, (a, b), (h, h)) / norm
                 for h, norm in enumerate(basis_norms(pi, basis)))


def arms_squared(x, y, z):
    """Recover positive arm squares from the pairs uv, uz and vz."""
    return (x*y/z, x*z/y, y*z/x)


def transform(table, basis):
    """Apply the basis on each tensor index. Missing ordinary patterns have mass zero."""
    degree = len(next(iter(table)))
    modes = range(len(basis))
    keys = tuple(product(modes, repeat=degree))
    data = table
    for axis in range(degree):
        data = {key: sum(m * data.get(key[:axis] + (x,) + key[axis + 1:], 0)
                         for x, m in enumerate(basis[key[axis]]) if m) for key in keys}
    return data


def triples(pi, basis):
    return {(i,j,k): sum(p * basis[i][x] * basis[j][x] * basis[k][x]
                         for x, p in enumerate(pi))
            for i,j,k in product(range(len(basis)), repeat=3)}


def mismatches(T, norms, coeff):
    """Yield mode triples violating the star equality, with signs checked separately."""
    squares = tuple(arms_squared(T[h,h,0]/n, T[h,0,h]/n, T[0,h,h]/n)
                    for h, n in enumerate(norms))
    for (i, j, k), C in coeff.items():
        obs = T[i,j,k]
        expected = C**2 * squares[i][0] * squares[j][1] * squares[k][2]
        if obs**2 != expected or C * obs < 0:
            yield i, j, k


def failure_witness(T, norms, coeff):
    return next(mismatches(T, norms, coeff), None)


def star_scores(table, pi, basis, taxa, pairs):
    """Inspect ordinary probabilities using supplied pair moments for the same table."""
    a,b,c = sorted(taxa)
    C = triples(pi, basis)
    T = {key: moment(table, basis, (a,b,c), key) for key in C}
    norms = basis_norms(pi, basis)
    for i,n in enumerate(norms):
        if (T[i,i,0], T[i,0,i], T[0,i,i]) != (n*pairs[a,b][i], n*pairs[a,c][i], n*pairs[b,c][i]):
            raise ValueError("pair moments are inconsistent with the table")
    yield from mismatches(T, norms, C)


def triple_flags(T, norms, coeff):
    failures = set()
    for taxa in combinations(range(4), 3):
        tri = {tuple(key[i] for i in taxa): value for key, value in T.items()
               if key[6 - sum(taxa)] == 0}
        if failure_witness(tri, norms, coeff) is not None:
            failures.add(taxa)
    return failures


def edge_witness(T, order, size):
    """Return coordinates violating cut contraction in the order a,b,c,d."""
    reordered = {tuple(key[i] for i in order): value for key, value in T.items()}
    inverse = tuple(Fraction(1) / reordered[h,0,h,0] for h in range(size))
    for (i, j, k, m), value in reordered.items():
        projected = sum(reordered[i,j,h,0] * reordered[h,0,k,m] * inv
                        for h, inv in enumerate(inverse))
        if value != projected:
            return i, j, k, m
    return None


def paired(failed, order):
    a, b, c, d = order
    def active(x, y, z):
        return tuple(sorted((x, y, z))) in failed
    return (active(a,b,c) == active(a,b,d) and active(c,d,a) == active(c,d,b))


def pair_products(T, i):
    return (T[i,i,0,0]*T[0,0,i,i], T[i,0,i,0]*T[0,i,0,i], T[i,0,0,i]*T[0,i,i,0])


def canonical(a, b, c, d):
    return tuple(sorted((tuple(sorted((a, b))), tuple(sorted((c, d))))))


def decode(T, norms, coeff):
    """Decode a strict level-one quartet from its ordinary orthogonal moments."""
    failed = triple_flags(T, norms, coeff)
    if len(failed) == 3:
        passing, = set(combinations(range(4), 3)) - failed
        hybrid, = set(range(4)) - set(passing)
        products = pair_products(T, 1)
        choice, = [order for order, p in zip(SPLITS, products) if p == min(products)]
        partner = choice[choice.index(hybrid) ^ 1]
        return "four cycle", (hybrid, partner)
    kind = {0: "tree", 2: "single triangle", 4: "double triangle"}.get(len(failed))
    if kind is None:
        raise ValueError("unrecognized trinet signature")
    candidates = [order for order in SPLITS if paired(failed, order)
                  and edge_witness(T, order, len(norms)) is None]
    if len(candidates) != 1:
        raise ValueError("no unique split in the strict level-one model")
    return kind, canonical(*candidates[0])


def shape_and_split(table, pi, basis, equal_input=False):
    """Use the F81 partition oracle as an optional independent comparison."""
    out = decode(transform(table, basis), basis_norms(pi, basis), triples(pi, basis))
    if equal_input and out[0] == "double triangle":
        masses = partition_masses(table, pi)
        patterns = ((0,0,1,1), (0,1,0,1), (0,1,1,0))
        order, = [s for s, p in zip(SPLITS, patterns) if masses[p] > 0]
        if canonical(*order) != out[1]:
            raise ValueError("F81 partition cut disagrees with contraction")
    return out


def restricted_growth(n):
    if n == 0:
        yield ()
    elif n == 1:
        yield (0,)
    else:
        for prefix in restricted_growth(n - 1):
            for label in range(max(prefix) + 2):
                yield (*prefix, label)


def partition_masses(table, pi):
    """Invert the observed F81 equality patterns for four leaves."""
    partitions = sorted(restricted_growth(4), key=lambda p: -len(set(p)))
    masses = {}
    for pattern in partitions:
        residual = table[pattern]
        for fine, mass in masses.items():
            assigned = {}
            for block, state in zip(fine, pattern):
                if assigned.setdefault(block, state) != state:
                    break
            else:
                residual -= mass * prod(pi[s] for s in assigned.values())
        masses[pattern] = residual / prod(pi[s] for s in set(pattern))
    return masses
