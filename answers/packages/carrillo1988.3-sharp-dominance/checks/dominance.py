"""Exact all-completions comparisons for natural affine gap penalties.

A column is a bit mask of its emitting rows. Orders are last-letter indices.
An edge (i,j,a,b) has opening prices a if i emits alone, b if j emits alone.
Difference is always cost of the first record minus cost of the second.
"""


def orientation(x, y):
    return (x > y) - (x < y)


def timing(k, columns, first=False):
    # Positive larger rank means more recent in the past, or earlier in the future.
    if first:
        columns = columns[::-1]
    rank = [0] * k
    for index, mask in enumerate(columns, 1):
        for row in range(k):
            if mask >> row & 1:
                rank[row] = index
    return rank


def delta(s, t, i, j, a, b, future):
    price = a if future == 1 else b if future == -1 else 0
    return price * (int(orientation(t[i], t[j]) == future)
                    - int(orientation(s[i], s[j]) == future))


def unrestricted(s, t, live, edges):
    gain = 0
    for i, j, a, b in edges:
        if live[i] and live[j]:
            future = orientation(t[i], t[j])
        else:
            future = orientation(live[i], live[j])
        gain += delta(s, t, i, j, a, b, future)
    return gain


def first_blocks(profile, rows):
    blocks = []
    for mask in profile:
        group = rows & mask
        if group:
            blocks.append(group)
            rows ^= group
    return blocks


def profile_bound(s, t, left_blocks, right_blocks, edges):
    """Blocks list the disjoint first-appearance row sets of each profile in order.

    Every edge is given with its left-profile endpoint first. A missing endpoint
    is exhausted. The result excludes the scalar difference of prefix costs.
    """
    r, c = len(left_blocks), len(right_blocks)
    def block_ids(blocks):
        ids = {}
        for h, mask in enumerate(blocks):
            while mask:
                bit = mask & -mask
                ids[bit.bit_length() - 1] = h
                mask ^= bit
        return ids
    left_ids, right_ids = block_ids(left_blocks), block_ids(right_blocks)
    left = [[0] * (c + 1) for _ in range(r + 1)]
    right = [[0] * (c + 1) for _ in range(r + 1)]
    forced = 0
    for i, j, a, b in edges:
        x, y = left_ids.get(i), right_ids.get(j)
        if x is None or y is None:
            forced += delta(s, t, i, j, a, b, orientation(x is not None, y is not None))
        else:
            left[x][y] += delta(s, t, i, j, a, b, 1)
            right[x][y] += delta(s, t, i, j, a, b, -1)
    for x in range(r - 1, -1, -1):
        for y in range(c - 1, -1, -1):
            left[x][y] += left[x][y+1]
            right[x][y] += right[x+1][y]
    # Suffix optimum, retaining only the next and current row.
    below = None
    for x in range(r, -1, -1):
        row = [0] * (c + 1)
        for y in range(c, -1, -1):
            choices = []
            if x < r:
                choices.append(left[x][y] + below[y])
            if y < c:
                choices.append(right[x][y] + row[y+1])
            if x < r and y < c:
                choices.append(left[x][y+1] + right[x+1][y] + below[y+1])
            row[y] = max(choices, default=0)
        below = row
    return forced + below[0]


def prune_cell(records, budget, gain):
    """Keep (prefix cost, shape, suffix lower bound) records for one cell.

    gain(s,t) bounds the extra suffix cost for s versus t. First among equal
    records wins. A caller seeking all traceback paths must store ties separately.
    """
    keep = []
    for item in records:
        cost, shape, lower = item
        if cost + lower > budget:
            continue
        if any(old + gain(old_shape, shape) <= cost for old, old_shape, _ in keep):
            continue
        keep = [record for record in keep
                if cost + gain(shape, record[1]) > record[0]]
        keep.append(item)
    return keep
