#!/usr/bin/env python3
"""Exact checks of the literal Fitch two-leaf correlation and cherry statistic."""
from itertools import combinations
from math import comb
from pathlib import Path
import json
from checkpoint_uniqueness import adjacency, fitch, trees
from cherries import recover_cherries


def path_poly(n):
    return [2**j * comb(n + 1 - j, j) for j in range((n + 1)//2 + 1)]


def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def coefficient(p, k):
    return p[k] if 0 <= k < len(p) else 0


def branch_sizes(graph, n, a, b):
    parents, stack = {a: None}, [a]
    while stack:
        u = stack.pop()
        if u == b:
            break
        for v in graph[u]:
            if v not in parents:
                parents[v] = u
                stack.append(v)
    path, u = [], b
    while u is not None:
        path.append(u)
        u = parents[u]
    path.reverse()
    sizes = []
    for i, u in enumerate(path[1:-1], 1):
        root = next(v for v in graph[u] if v not in (path[i-1], path[i+1]))
        todo, seen, count = [root], {u}, 0
        while todo:
            v = todo.pop()
            if v in seen:
                continue
            seen.add(v)
            count += v < n
            todo.extend(graph[v])
        sizes.append(count)
    assert sum(sizes) == n-2
    return sizes


def partitions(total, minimum=1):
    if total == 0:
        yield ()
    for a in range(minimum, total+1):
        for tail in partitions(total-a, a):
            yield (a, *tail)


def main():
    report = dict(labeled_trees=0, endpoint_polynomial_checks=0,
                  cherry_statistic_checks=0, size_partitions=0,
                  coefficient_comparisons=0, sharp_boundary_cases=0,
                  complete_alignment_recoveries=0)
    for n in range(3, 8):
        for edges in trees(n):
            graph = adjacency(edges)
            scores = [fitch(graph, set(range(n)), f) for f in range(1 << n)]
            report['labeled_trees'] += 1
            expected = [[a+1,b+1] for a,b in combinations(range(n),2)
                        if graph[a] == graph[b]]
            for k in range(1, (n-3)//2+1):
                alignment = [''.join(str(f >> a & 1) for a in range(n))
                             for f, score in enumerate(scores) if score <= k]
                assert recover_cherries(alignment,k)['cherries'] == expected
                report['complete_alignment_recoveries'] += 1
            for a, b in combinations(range(n), 2):
                sizes, p = branch_sizes(graph, n, a, b), [1]
                for size in sizes:
                    p = multiply(p, path_poly(size-1))
                actual = [0] * (n//2+2)
                for f, score in enumerate(scores):
                    actual[score] += 1 if (f>>a & 1) == (f>>b & 1) else -1
                for k in range(len(actual)):
                    assert actual[k] == 2*(coefficient(p,k)-coefficient(p,k-1))
                    assert sum(actual[:k+1]) == 2*coefficient(p,k)
                report['endpoint_polynomial_checks'] += 1
                for k in range(1, (n-3)//2+1):
                    value = sum(actual[:k+1])
                    ceiling = 2*coefficient(path_poly(n-3),k)
                    assert value <= ceiling
                    assert (value == ceiling) == (len(sizes) == 1)
                    report['cherry_statistic_checks'] += 1
    for total in range(1, 29):
        for sizes in partitions(total):
            p = [1]
            for size in sizes:
                p = multiply(p, path_poly(size-1))
            span = total-1
            top = path_poly(span)
            report['size_partitions'] += 1
            for k in range(total//2+2):
                assert coefficient(p,k) <= coefficient(top,k)
                if len(sizes) >= 2 and k >= 1 and 2*k <= span:
                    assert coefficient(p,k) < coefficient(top,k)
                report['coefficient_comparisons'] += 1
    for k in range(2, 201):
        p = multiply(path_poly(1), path_poly(2*k-3))
        assert coefficient(p,k) == coefficient(path_poly(2*k-1),k)
        report['sharp_boundary_cases'] += 1
    report.update(status='passed', lean_compiled_by_this_check=False,
                  graph_max_leaves=7, partition_max_branch_leaves=28)
    Path(__file__).with_name('correlation-verification.json').write_text(
        json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
