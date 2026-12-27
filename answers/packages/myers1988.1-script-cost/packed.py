"""Scalar and script algorithms for mismatch 2 and constant gap cost 1."""


def pack(bits, width):
    """Store successive binary characters from low to high within each word."""
    words = []
    for i, bit in enumerate(bits):
        if i % width == 0:
            words.append(0)
        words[-1] |= int(bit) << (i % width)
    return len(bits), words


def _read(words, i, k, width):
    q, r = divmod(i, width)
    value = words[q] >> r
    if r + k > width:
        high = words[q + 1] & ((1 << (r + k - width)) - 1)
        value |= high << (width - r)
    if k == width:
        return value
    return value & ((1 << k) - 1)


def _shared(A, B, width, reverse):
    (m, x), (n, y) = A, B
    seen = 0
    while seen < n:
        k = min(n - seen, width)
        i = m - seen - k if reverse else seen
        j = n - seen - k if reverse else seen
        diff = _read(x, i, k, width) ^ _read(y, j, k, width)
        if diff:
            mask = 1 << (k - 1) if reverse else 1
            while not (mask & diff):
                mask = mask >> 1 if reverse else mask << 1
                seen += 1
            break
        seen += k
    return seen


def _scan(A, B, width):
    if A[0] < B[0]:
        A, B = B, A
    m, n = A[0], B[0]
    prefix = _shared(A, B, width, False)
    if m == n:
        return (0 if prefix == n else 2), prefix
    suffix = _shared(A, B, width, True)
    return (1 if prefix + suffix >= n else 2), prefix


def score(A, B, width):
    return _scan(A, B, width)[0]


def script(A, B, width):
    value, prefix = _scan(A, B, width)
    m, n = A[0], B[0]
    if value == 2:
        yield n
        yield -m
        return
    for _ in range(prefix):
        yield 0
    if value:
        yield n - m
        for _ in range(prefix, min(m, n)):
            yield 0
