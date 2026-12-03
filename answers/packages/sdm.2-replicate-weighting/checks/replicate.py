"""Exact rational SDM profile, weighted Gram correction and scale solve."""

from fractions import Fraction as Q


def transpose(matrix):
    return [list(column) for column in zip(*matrix)]


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def multiply(left, right):
    columns = transpose(right)
    return [[dot(row, column) for column in columns] for row in left]


def axpy(left, scalar, right):
    return [[a + scalar * b for a, b in zip(u, v)] for u, v in zip(left, right)]


def rref(matrix):
    rows = [list(map(Q, row)) for row in matrix]
    pivots = []
    for column in range(len(rows[0])):
        pos = len(pivots)
        index = next((i for i in range(pos, len(rows)) if rows[i][column]), None)
        if index is None:
            continue
        rows[pos], rows[index] = rows[index], rows[pos]
        factor = rows[pos][column]
        rows[pos] = [entry / factor for entry in rows[pos]]
        for i, row in enumerate(rows):
            if i != pos and row[column]:
                rows[i] = [a - row[column] * b for a, b in zip(row, rows[pos])]
        pivots.append(column)
    return rows, pivots


def kernel_rows(matrix):
    """Return row vectors spanning the right kernel."""
    rows, pivots = rref(matrix)
    free = [j for j in range(len(rows[0])) if j not in pivots]
    basis = []
    for j in free:
        direction = [Q(0)] * len(rows[0])
        direction[j] = Q(1)
        for i, p in enumerate(pivots):
            direction[p] = -rows[i][j]
        basis.append(direction)
    return basis


def design_contrasts(slots, offsets=True):
    """Slots are (locus, taxon1, taxon2) with each pair sorted."""
    pairs = sorted({(a, b) for _, a, b in slots})
    nuisance = [[int((a, b) == pair) for _, a, b in slots] for pair in pairs]
    if offsets:
        names = sorted({(p, x) for p, a, b in slots for x in (a, b)})
        index = {name: i for i, name in enumerate(names)}
        per_taxon = sorted({x for _, x in names})
        per_locus = sorted({p for p, _ in names})
        constraints = [[int(x == taxon) for _, x in names] for taxon in per_taxon]
        constraints.extend([int(p == locus) for p, _ in names] for locus in per_locus)
        for offset in kernel_rows(constraints):
            nuisance.append([offset[index[p, a]] + offset[index[p, b]] for p, a, b in slots])
    contrast = kernel_rows(nuisance)
    if not contrast:
        raise ValueError("no contrasts remain after profiling SDM nuisances")
    return contrast


def panel_matrix(slots, contrast, panel, loci):
    if len(panel) != len(slots):
        raise ValueError("one distance is required for each observed slot")
    result = [[Q(0)] * loci for _ in contrast]
    for row, c in zip(result, contrast):
        for (p, _, _), multiplier, value in zip(slots, c, panel):
            row[p] += multiplier * Q(value)
    return result


def gram(left, precision, right):
    return multiply(transpose(left), multiply(precision, right))


def cross_hessian(panels, precision):
    """Compute the corrected average cross-Gram using one pass over panels."""
    total = None
    diagonal_sum = None
    count = 0
    for panel in panels:
        self_gram = gram(panel, precision, panel)
        count += 1
        if total is None:
            total, diagonal_sum = panel, self_gram
        else:
            total = axpy(total, 1, panel)
            diagonal_sum = axpy(diagonal_sum, 1, self_gram)
    if count < 2:
        raise ValueError("at least two repeat panels are required")
    raw = axpy(gram(total, precision, total), -1, diagonal_sum)
    return [[entry / (count * (count - 1)) for entry in row] for row in raw]


def positive_definite(matrix):
    block = [row.copy() for row in matrix]
    if block != transpose(block):
        return False
    for i in range(len(block)):
        pivot = block[i][i]
        if pivot <= 0:
            return False
        for j in range(i + 1, len(block)):
            for k in range(i + 1, len(block)):
                block[j][k] -= block[j][i] * block[i][k] / pivot
    return True


def fit(hessian):
    """Return a strictly positive affine minimizer, or identify the obstruction."""
    k = len(hessian)
    centered = [[Q(int(row == col) - int(row == k - 1)) for col in range(k - 1)]
                for row in range(k)]
    tangent_rows = transpose(centered)
    normalized_hessian = gram(centered, hessian, centered)
    if not positive_definite(normalized_hessian):
        raise ValueError("the tangent quadratic is not positive definite")
    rhs = [-dot(row, [sum(h) for h in hessian]) for row in tangent_rows]
    aug = [row + [target] for row, target in zip(normalized_hessian, rhs)]
    solved, _ = rref(aug)
    coordinate = [row[-1] for row in solved]
    result = [1 + dot(row, coordinate) for row in centered]
    if any(x <= 0 for x in result):
        raise ValueError("the affine minimizer has a nonpositive scale")
    return tuple(result)
