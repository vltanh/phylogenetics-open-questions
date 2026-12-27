"""Stream an optimal integer script with affine gap costs."""


def _cut(A, B, cost, g, h, a, b, m, n, start, end):
    """Remember the first step into the split row on a cheapest path."""
    mid = max(1, m // 2)
    prev = None
    for i in range(m + 1):
        row = []
        for j in range(n + 1):
            if not (i or j):
                row.append({start: (0, None)})
                continue
            cell = {}

            def step(op, source, weight):
                def extend(last):
                    value, _ = source[last]
                    charge = g if op and last != op else 0
                    return value + weight + charge

                last = min(source, key=extend)
                label = (j, op) if i == mid and op != 1 else source[last][1]
                cell[op] = extend(last), label

            if i and j:
                step(0, prev[j - 1], cost(A[a + i - 1], B[b + j - 1]))
            if i:
                step(-1, prev[j], h)
            if j:
                step(1, row[j - 1], h)
            row.append(cell)
        prev = row
    leaf = prev[n]
    if end is None:
        end = min(leaf, key=lambda state: leaf[state][0])
    return leaf[end][1]


def _raw(A, B, cost, g, h):
    # A pending integer denotes a block of deletions.
    stack = [(0, 0, len(A), len(B), 0, None)]
    while stack:
        current = stack.pop()
        if isinstance(current, int):
            yield -current
            continue
        a, b, m, n, start, end = current
        if not m:
            if n:
                yield n
            continue
        if not n:
            yield -m
            continue
        j, state = _cut(A, B, cost, g, h, a, b, m, n, start, end)
        if m == 1:
            before = j - (state == 0)
            if before:
                yield before
            yield state
            if j < n:
                yield n - j
            continue
        i = m // 2
        if j < n:
            stack.append((a + i, b + j, m - i, n - j, state, end))
        elif stack and isinstance(stack[-1], int):
            stack[-1] += m - i
        else:
            stack.append(m - i)
        if j:
            stack.append((a, b, i, j, start, state))
        else:
            yield -i


def trace(A, B, cost, g, h):
    """Yield 0 per replacement, +k for insertion, -k for deletion."""
    flip = len(B) > len(A)
    if flip:
        raw = _raw(B, A, lambda b, a: cost(a, b), g, h)
    else:
        raw = _raw(A, B, cost, g, h)
    ins = delete = 0
    for op in raw:
        if flip:
            op = -op
        if op > 0:
            ins += op
        elif op < 0:
            delete -= op
        else:
            if ins:
                yield ins
            if delete:
                yield -delete
            ins = delete = 0
            yield 0
    if ins:
        yield ins
    if delete:
        yield -delete
