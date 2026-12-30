"""Recognize biconvexity and compute a minimum cover from row intervals."""
from __future__ import annotations

import argparse
import json
from pathlib import Path


def by_start(n, rows):
    buckets = [[] for _ in range(n)]
    for i, row in enumerate(rows):
        if row is not None:
            buckets[row[0]].append(i)
    return buckets


def components(n, rows):
    current, end = [], -1
    for start, group in enumerate(by_start(n, rows)):
        if not group:
            continue
        if current and start > end:
            yield current
            current = []
        current.append(group)
        end = max(end, *(rows[i][1] for i in group))
    if current:
        yield current


def order_component(n, rows, groups):
    # Choose the longest row at each extreme endpoint.
    first = max(groups[0], key=lambda i: rows[i][1])
    last = max((i for group in groups for i in group), key=lambda i: (rows[i][1], -rows[i][0]))
    start, end = rows[first][0], rows[last][1]
    span = end-start+1
    buckets = [[] for _ in range(5*span)]
    high = -1
    single, pair = (n, None), (n, None)
    for group in groups:
        # Updates take effect after the entire group of equal left endpoints.
        new_high, new_single, new_pair = high, single, pair
        for i in group:
            left, right = rows[i]
            new_high = max(new_high, right)
            outer = (i in (first, last) or right < rows[first][1] or
                     rows[last][0] < left or high > right)
            if not outer:
                key = span + left + right - 2*start
            else:
                if pair[0] < right:
                    return None, [*pair[1], i]
                if single[0] < right:
                    key = 4*span + left - right
                    if right < new_pair[0]:
                        new_pair = (right, (single[1], i))
                else:
                    key = right - left
                if right < new_single[0]:
                    new_single = (right, i)
            buckets[key].append(i)
        high, single, pair = new_high, new_single, new_pair
    return [i for bucket in buckets for i in bucket], None


def recognize(n, rows):
    order = []
    for groups in components(n, rows):
        piece, witness = order_component(n, rows, groups)
        if witness is not None:
            return None, witness
        order.extend(piece)
    order.extend(i for i, row in enumerate(rows) if row is None)
    return order, None


class FreeColumns:
    """Word masks for free columns and unions of consecutive exhausted blocks."""

    def __init__(self, n):
        self.n = n
        self.width = w = max(1, n.bit_length() // 2)
        self.bits = [(1 << min(w, n-i))-1 for i in range(0, n, w)]
        size = len(self.bits)+1
        self.parent = list(range(size))
        self.next = list(range(size))
        self.size = [1]*size

    def find(self, i):
        root = i
        while root != self.parent[root]:
            root = self.parent[root]
        while i != root:
            previous = self.parent[i]
            self.parent[i] = root
            i = previous
        return root

    def exhaust(self, block):
        a, b = self.find(block), self.find(block+1)
        if self.size[a] < self.size[b]:
            a, b = b, a
        self.parent[b] = a
        self.size[a] += self.size[b]
        self.next[a] = max(self.next[a], self.next[b])

    def take(self, left, right):
        block, offset = divmod(left, self.width)
        options = self.bits[block] & ~((1 << offset)-1)
        if not options:
            block = self.next[self.find(block+1)]
            if block == len(self.bits):
                return None
            options = self.bits[block]
        bit = options & -options
        j = block*self.width + bit.bit_length()-1
        if j > right:
            return None
        self.bits[block] ^= bit
        if not self.bits[block]:
            self.exhaust(block)
        return j


def minimum_cover(n, rows):
    ends = [[] for _ in range(n)]
    for i, row in enumerate(rows):
        if row is not None:
            ends[row[1]].append(i)
    free = FreeColumns(n)
    owner, low = [None]*n, [n]*n
    for right, group in enumerate(ends):
        for i in group:
            left = rows[i][0]
            j = free.take(left, right)
            if j is None:
                low[right] = min(low[right], left)
            else:
                owner[j] = i

    boundary = n
    columns, selected = [], []
    for j in reversed(range(n)):
        boundary = min(boundary, low[j])
        i = owner[j]
        if j >= boundary:
            if i is None:
                raise ArithmeticError("Marked column has no matching edge.")
            columns.append(j)
            boundary = min(boundary, rows[i][0])
        elif i is not None:
            selected.append(i)
    matches = [[i, j] for j, i in enumerate(owner) if i is not None]
    return {"size": len(matches), "rows": selected, "columns": columns}, matches


def solve(data):
    n, rows = data["columns"], data["rows"]
    if type(n) is not int or n < 0 or not isinstance(rows, list):
        raise ValueError("Use a nonnegative column count and an array of rows.")
    for row in rows:
        if row is not None and (not isinstance(row, list) or len(row) != 2
                                or any(type(j) is not int for j in row)
                                or not 0 <= row[0] <= row[1] < n):
            raise ValueError("Provide a closed interval of column indices or null.")
    order, witness = recognize(n, rows)
    cover, matching = minimum_cover(n, rows)
    return dict(biconvex=order is not None, row_order=order, obstruction=witness,
                cover=cover, matching=matching)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path)
    args = parser.parse_args()
    try:
        print(json.dumps(solve(json.loads(args.model.read_text())), indent=2))
    except (KeyError, ValueError, TypeError) as exc:
        parser.error(str(exc))
