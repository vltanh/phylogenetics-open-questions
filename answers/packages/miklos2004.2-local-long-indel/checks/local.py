"""Exact local long-indel table inference with nonnegative rational inputs."""

from fractions import Fraction as F
from math import lcm
from typing import NamedTuple

Matrix = list[list[F]]


def zeros(rows, cols):
    return [[F(0)] * cols for _ in range(rows)]


def product_grid(first, second):
    return [[a * b for b in second] for a in first]


def flipped(p):
    return [row[::-1] for row in p[::-1]]


def matrix_sum(first, second):
    return sum(a*b for row_a, row_b in zip(first, second, strict=True)
               for a, b in zip(row_a, row_b, strict=True))


def convolution(first, second, height, width):
    """Cropped 2D polynomial product by nonnegative integer packing."""
    if height < 0 or width < 0:
        raise ValueError("convolution dimensions must be nonnegative")
    if not height or not width or not first or not second or not first[0] or not second[0]:
        return zeros(height, width)
    a, b = first[:height], second[:height]
    wa, wb = min(width, len(first[0])), min(width, len(second[0]))
    a = [tuple(map(F, row[:wa])) for row in a]
    b = [tuple(map(F, row[:wb])) for row in b]
    if any(len(row) != wa for row in a) or any(len(row) != wb for row in b):
        raise ValueError("each convolution operand must be rectangular")
    if any(p < 0 for table in (a, b) for row in table for p in row):
        raise ValueError("integer packing requires nonnegative coefficients")
    den_a = lcm(*(p.denominator for row in a for p in row))
    den_b = lcm(*(p.denominator for row in b for p in row))
    ai = [[int(p*den_a) for p in row] for row in a]
    bi = [[int(p*den_b) for p in row] for row in b]
    max_a, max_b = max(map(max, ai)), max(map(max, bi))
    if not max_a or not max_b:
        return zeros(height, width)
    bound = max_a * max_b * min(len(a)*wa, len(b)*wb)
    slot = (bound.bit_length()+7) // 8
    stride = wa+wb-1

    def pack(table, table_width):
        padding = b"\0" * (slot*(stride-table_width))
        return int.from_bytes(b"".join(
            b"".join(p.to_bytes(slot, "little") for p in row) + padding
            for row in table), "little")

    raw = pack(ai, wa) * pack(bi, wb)
    packed = raw.to_bytes((len(a)+len(b)-1)*stride*slot, "little")
    denominator = den_a * den_b
    answer = zeros(height, width)
    for i in range(min(height, len(a)+len(b)-1)):
        for j in range(min(width, wa+wb-1)):
            index = (i*stride+j)*slot
            answer[i][j] = F(int.from_bytes(packed[index:index+slot], "little"), denominator)
    return answer


def online(start, intermediate, likelihood):
    """F = likelihood * (start + intermediate * F), with row-causal kernel."""
    height, width = len(start), len(start[0])
    incoming = [row.copy() for row in start]
    total = zeros(height, width)

    def fill(a, b):
        if b-a == 1:
            total[a] = [x*y for x,y in zip(likelihood[a], incoming[a], strict=True)]
            return
        cut = (a+b)//2
        fill(a, cut)
        cross = convolution(total[a:cut], intermediate, b-a, width)
        for i in range(cut, b):
            incoming[i] = [x+y for x,y in zip(incoming[i], cross[i-a], strict=True)]
        fill(cut, b)

    fill(0, height)
    return total, incoming


def preprocess(tables, rows, cols, gamma):
    kernels = [zeros(rows, cols) for _ in range(4)]
    for index, (table, shift) in enumerate(zip(tables, (1, 1, 0, 0), strict=True)):
        for (i, j), raw_mass in table.items():
            mass = F(raw_mass)
            if type(i) is not int or type(j) is not int or i < 0 or j < 0 or mass < 0:
                raise ValueError("table coordinates must be nonnegative integers and masses nonnegative")
            if i+shift < rows and j+shift < cols:
                kernels[index][i+shift][j+shift] = mass*gamma**(i+shift)
    return kernels


class LocalResult(NamedTuple):
    total: F
    matched: F
    homology: Matrix
    start: Matrix
    end: Matrix


def prepare_inputs(match, gamma, prefixes, suffixes):
    gamma = F(gamma)
    prefixes = tuple(tuple(map(F, row)) for row in prefixes)
    suffixes = tuple(tuple(map(F, row)) for row in suffixes)
    match = tuple(tuple(map(F, row)) for row in match)
    if len(prefixes) != 2 or len(suffixes) != 2 or not all(prefixes):
        raise ValueError("two nonempty flank arrays starting at length zero are required for each end")
    height, width = map(len, prefixes)
    if (height, width) != tuple(map(len, suffixes)):
        raise ValueError("prefix and suffix arrays must cover the same observed lengths")
    if len(match) != height - 1 or any(len(row) != width - 1 for row in match):
        raise ValueError("match scores must cover exactly the positive residue coordinates")
    if not 0 < gamma < 1 or any(
        weight < 0 for table in (prefixes, suffixes, match) for row in table for weight in row
    ):
        raise ValueError("negative weight or invalid root geometric ratio")
    return match, gamma, prefixes, suffixes


def align_local(match, tables, gamma, prefixes, suffixes, require_match=False):
    """Return normalized-by-letter-factor likelihood and joint posterior flags.

    match has one row and column for each positive residue coordinate, not
    including the synthetic zero-prefix coordinates. Tables are L, N, R, B,
    indexed by counts of unmatched residues.
    """
    match, gamma, prefixes, suffixes = prepare_inputs(match, gamma, prefixes, suffixes)
    height, width = map(len, prefixes)
    d = [[F(0)] * width] + [[F(0), *row] for row in match]
    first, inner, last, no_match = preprocess(tables, height, width, gamma)
    if require_match:
        no_match = zeros(height, width)
    start = product_grid(*prefixes)
    end = product_grid(*suffixes)     # Indexed by suffix length.
    reverse_d = flipped(d)
    left = convolution(start, first, height, width)
    right = convolution(end, last, height, width)
    fwd, _ = online(left, inner, d)
    g_rev, bwd_reversed = online(right, inner, reverse_d)
    bwd = flipped(bwd_reversed)
    no_match_by_end = convolution(start, no_match, height, width)
    no_match_by_start = convolution(end, no_match, height, width)
    h = matrix_sum(fwd, flipped(right))
    loss = matrix_sum(no_match_by_end, flipped(end))
    z = h+loss
    if not z:
        return LocalResult(F(0), F(0), zeros(height, width), zeros(height, width), zeros(height, width))
    starts = flipped(convolution(g_rev, first, height, width))
    ends = convolution(fwd, last, height, width)
    joint_start = [[start[i][j]*(starts[i][j]+no_match_by_start[-1-i][-1-j])/z
                    for j in range(width)] for i in range(height)]
    joint_end = [[end[-1-i][-1-j]*(ends[i][j]+no_match_by_end[i][j])/z
                  for j in range(width)] for i in range(height)]
    return LocalResult((1-gamma)*z, (1-gamma)*h,
                       [[fwd[i][j]*bwd[i][j]/z for j in range(width)] for i in range(height)],
                       joint_start, joint_end)


def best_local(match, tables, gamma, prefixes, suffixes, require_match=False):
    """Highest-weight latent interval and core alignment, with fixed tie order."""
    match, gamma, prefixes, suffixes = prepare_inputs(match, gamma, prefixes, suffixes)
    height, width = map(len, prefixes)
    first, inner, last, no_match = preprocess(tables, height, width, gamma)
    if require_match:
        no_match = zeros(height, width)
    start = product_grid(*prefixes)
    end = flipped(product_grid(*suffixes))
    def positive(table):
        return [(i,j,mass) for i,row in enumerate(table) for j,mass in enumerate(row) if mass]

    leading, junction, trailing, sterile = map(positive, (first, inner, last, no_match))
    best = zeros(height, width)
    previous = {}
    value = F(0)
    first_boundary = last_boundary = last_match = None
    for i in range(height):
        for j in range(width):
            for a,b,mass in sterile:
                if a <= i and b <= j:
                    w = start[i-a][j-b]*mass*end[i][j]
                    if w > value:
                        value = w
                        first_boundary, last_boundary, last_match = (i-a,j-b), (i,j), None
            if not i or not j:
                continue
            d = match[i-1][j-1]
            for a,b,mass in leading:
                if a <= i and b <= j:
                    from_cut = d*mass*start[i-a][j-b]
                    if from_cut > best[i][j]:
                        best[i][j] = from_cut
                        previous[i,j] = ((i-a,j-b), False)
            for a,b,mass in junction:
                if a <= i and b <= j:
                    after_match = d*mass*best[i-a][j-b]
                    if after_match > best[i][j]:
                        best[i][j] = after_match
                        previous[i,j] = ((i-a,j-b), True)
            if best[i][j]:
                for a,b,mass in trailing:
                    u,v = i+a,j+b
                    if u < height and v < width:
                        w = best[i][j]*mass*end[u][v]
                        if w > value:
                            value = w
                            first_boundary, last_boundary, last_match = None, (u,v), (i,j)
    if not value:
        return F(0), None
    matches = []
    while last_match is not None:
        matches.append(last_match)
        position, is_match = previous[last_match]
        if is_match:
            last_match = position
        else:
            first_boundary, last_match = position, None
    return (1-gamma)*value, (first_boundary, tuple(reversed(matches)), last_boundary)


def conditioned_bayes_factor(data, length_only, at_least_one_match=True):
    """Compare to independent stationary letters with the same total lengths."""
    n = data.matched if at_least_one_match else data.total
    d = length_only.matched if at_least_one_match else length_only.total
    if not d:
        raise ValueError("core model assigns zero chance to these lengths")
    return n/d


def total_variation_certificate(lower, upper):
    lower, upper = F(lower), F(upper)
    if not 0 < lower <= upper:
        raise ValueError("positive ordered likelihood bounds required")
    return 1 - lower/upper
