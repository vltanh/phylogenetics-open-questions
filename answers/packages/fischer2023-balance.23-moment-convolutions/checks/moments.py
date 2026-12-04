"""Exact Catalan totals of powers of the Colless index, indexed by internal size."""
from math import comb


def product(a, b):
    """Polynomial product of nonnegative integer arrays by carry-free packing."""
    if not a or not b:
        return []
    size = len(a) + len(b) - 1
    bound = min(len(a), len(b)) * max(a) * max(b)
    if not bound:
        return [0] * size
    width = (bound.bit_length() + 7) // 8
    def pack(values):
        return int.from_bytes(b''.join(v.to_bytes(width, 'little') for v in values), 'little')
    result = (pack(a) * pack(b)).to_bytes(width * size, 'little')
    return [int.from_bytes(result[pos:pos+width], 'little') for pos in range(0, len(result), width)]


def split_sum(a, b, p):
    """Coefficient at k sums a[i]*b[j]*abs(i-j)**p over i+j=k."""
    n = len(a)
    if p == 0:
        return product(a, b)[:n]
    result = [0] * n
    def visit(lo, hi):
        if hi-lo <= 1 or 2*lo >= n:
            return
        mid = (lo+hi)//2
        start = lo+mid
        if start < n:
            for e in range(p+1):
                sign = (-1)**e * comb(p, e)
                for low, high in ((a, b), (b, a)):
                    lhs = [low[i] * i**e for i in range(lo, mid)]
                    rhs = [high[j] * j**(p-e) for j in range(mid, hi)]
                    block = product(lhs, rhs)
                    for d in range(min(len(block), n-start)):
                        result[start+d] += sign*block[d]
        visit(lo, mid)
        visit(mid, hi)
    visit(0, n)
    return result


def totals(max_internal, max_order):
    """Return rows A[r][i] = sum over plane trees of internal size i of C(T)**r."""
    if min(max_internal, max_order) < 0:
        raise ValueError('nonnegative internal size and moment order required')
    n = max_internal+1
    central = [1]
    for i in range(1, n):
        central.append(central[-1] * (4*i-2) // i)
    rows = [[central[i]//(i+1) for i in range(n)]]
    for r in range(1, max_order+1):
        source = [0]*n
        for u in range(r):
            for v in range(u, min(r-1, r-u)+1):
                p = r-u-v
                factor = comb(r, u)*comb(r-u, v)*(1 if u == v else 2)
                term = split_sum(rows[u], rows[v], p)
                for i in range(n-1):
                    source[i+1] += factor*term[i]
        rows.append(product(central, source)[:n])
    return rows
