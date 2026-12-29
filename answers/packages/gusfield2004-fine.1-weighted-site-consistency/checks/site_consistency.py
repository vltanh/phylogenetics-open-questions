"""Maximum-weight compatible columns of a consecutive-ones matrix.

The optional counting pass returns counts of optimal labelled retention sets.
Invoke with JSON on stdin, as documented in the README.
"""
import argparse
import json
import subprocess
import sys


def find_order(rows, m, executable):
    n = len(rows)
    if n <= 2 or m == 0:
        return list(range(n))
    if executable is None:
        raise ValueError("supply the PC-tree executable or a consecutive row order")
    columns = ["".join(str(row[j]) for row in rows) for j in range(m)]
    process = subprocess.run([executable], text=True, capture_output=True,
                             input=f"{n} {m}\n" + "\n".join(columns) + "\n")
    if process.returncode == 2:
        raise ValueError("matrix has no consecutive-ones row order")
    process.check_returncode()
    return [int(word) for word in process.stdout.split()]


def optimize(matrix, weights=None, order=None, order_tool=None, count=False):
    """Return the minimum deletion cost and one optimal retention set (zero-based)."""
    n = len(matrix)
    m = len(matrix[0]) if n else (len(weights) if weights is not None else 0)
    if any(len(row) != m or any(type(x) is not int or x not in (0, 1) for x in row)
           for row in matrix):
        raise ValueError("expected a rectangular integer zero-one matrix")
    if weights is None:
        weights = [1] * m
    if len(weights) != m or any(type(x) is not int or x <= 0 for x in weights):
        raise ValueError("expected one positive integer weight per column")
    if order is None:
        order = find_order(matrix, m, order_tool)
    seen = [False] * n
    if len(order) != n:
        raise ValueError("row order has the wrong length")
    for row in order:
        if type(row) is not int or not 0 <= row < n or seen[row]:
            raise ValueError("row order must be a permutation")
        seen[row] = True

    bounds = []
    marked = [False] * n
    for j in range(m):
        first, last, size = n, -1, 0
        for i, row in enumerate(order):
            if matrix[row][j]:
                first = min(first, i)
                last = i
                size += 1
        if size and size != last - first + 1:
            raise ValueError("a column is not consecutive in the supplied order")
        bounds.append((first, last))
        if size:
            marked[first] = marked[last] = True

    rank = [0] * n
    t = 0
    for i in range(n):
        if marked[i]:
            rank[i] = t
            t += 1
    def grid(value):
        return [[value] * t for _ in range(t + 1)]

    weight = grid(0)
    groups = grid(None)
    starts = [[] for _ in range(t)]
    empty = []
    for j, (first, last) in enumerate(bounds):
        if last < 0:
            empty.append(j)
            continue
        a, b = rank[first], rank[last]
        if groups[a][b] is None:
            groups[a][b] = []
            starts[a].append(b)
        groups[a][b].append(j)
        weight[a][b] += weights[j]

    score = grid(0)
    choice = grid(-1)
    ways = grid(1) if count else None
    for a in range(t - 1, -1, -1):
        for b in range(a, t):
            best = score[a + 1][b]
            if count:
                number = ways[a + 1][b]
            for k in starts[a]:
                if k >= b:
                    continue
                value = score[a][k] + score[k + 1][b]
                if value > best:
                    best, choice[a][b] = value, k
                    if count:
                        number = ways[a][k] * ways[k + 1][b]
                elif count and value == best:
                    number += ways[a][k] * ways[k + 1][b]
            score[a][b] = best + weight[a][b]
            if count:
                ways[a][b] = number

    kept = [False] * m
    for j in empty:
        kept[j] = True
    stack = [(0, t - 1)] if t else []
    while stack:
        a, b = stack.pop()
        if a > b:
            continue
        for j in groups[a][b] or ():
            kept[j] = True
        k = choice[a][b]
        if k < 0:
            stack.append((a + 1, b))
        else:
            stack.extend(((a, k), (k + 1, b)))
    retained = [j for j in range(m) if kept[j]]
    result = {"deletion_cost": sum(weights[j] for j in range(m) if not kept[j]),
              "retained": retained, "row_order": list(order)}
    if not count:
        return result

    total = ways[0][t - 1] if t else 1
    usage = [0] * m
    for j in empty:
        usage[j] = total
    contexts = grid(0)
    if t:
        contexts[0][t - 1] = 1
    for a in range(t):
        for b in range(t - 1, a - 1, -1):
            outside = contexts[a][b]
            if not outside:
                continue
            for j in groups[a][b] or ():
                usage[j] = outside * ways[a][b]
            threshold = score[a][b] - weight[a][b]
            if a < b and score[a + 1][b] == threshold:
                contexts[a + 1][b] += outside
            for k in starts[a]:
                if k < b and score[a][k] + score[k + 1][b] == threshold:
                    contexts[a][k] += outside * ways[k + 1][b]
                    contexts[k + 1][b] += outside * ways[a][k]
    result.update(optimum_count=total, retention_counts=usage)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order-tool")
    parser.add_argument("--count", action="store_true")
    args = parser.parse_args()
    data = json.load(sys.stdin)
    print(json.dumps(optimize(data["matrix"], data.get("weights"), data.get("order"),
                              args.order_tool, args.count)))
