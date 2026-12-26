#!/usr/bin/env python3
"""Exact one-run UPGMA guide uniqueness certificate; standard-library only.

Arithmetic uses Fraction throughout. A binary guide is its unordered clade set.
With sequences, test every optimal progressive alignment under the cross-profile score.
"""
from __future__ import annotations
import argparse
from fractions import Fraction
import heapq
import json
from typing import Iterable


def read_matrix(raw: list[list[int | str]]) -> list[list[Fraction]]:
    n = len(raw)
    if not n or any(len(row) != n for row in raw):
        raise ValueError("a nonempty square matrix is required")
    if any(isinstance(x, (float, bool)) for row in raw for x in row):
        raise ValueError("use integers or exact rational strings, never floats")
    d = [[Fraction(x) for x in row] for row in raw]
    if any(d[i][j] != d[j][i] for i in range(n) for j in range(n)):
        raise ValueError("the matrix must be symmetric")
    if any(d[i][i] != 0 for i in range(n)):
        raise ValueError("diagonal entries must be zero")
    if any(x < 0 for row in d for x in row):
        raise ValueError("dissimilarities must be nonnegative")
    return d


def _key(a: int, b: int) -> tuple[int, int]:
    return (a, b) if a < b else (b, a)


def _run(d: list[list[Fraction]], forced: Iterable[tuple[tuple[int, ...], tuple[int, ...]]] = ()):
    n = len(d)
    active = set(range(n))
    blocks = {i: (i,) for i in active}
    weights = {i: 1 for i in active}
    distances = {(i, j): d[i][j] for i in active for j in active if i < j}
    heap = [(v, i, j) for (i, j), v in distances.items()]
    heapq.heapify(heap)
    events = []
    first_collision = None
    forced = list(forced)
    while len(active) > 1:
        while True:
            m, a, b = heapq.heappop(heap)
            if a in active and b in active:
                break
        popped = (m, a, b)
        if len(events) < len(forced):
            wanted_a, wanted_b = forced[len(events)]
            inverse = {v: k for k, v in blocks.items() if k in active}
            a, b = inverse[wanted_a], inverse[wanted_b]
            if distances[_key(a, b)] != m:
                raise ValueError("forced merge is not globally minimal")
            if _key(a, b) != popped[1:]:
                heapq.heappush(heap, popped)
        collision = None
        for c in sorted(active - {a, b}):
            if distances[_key(a, c)] == m:
                collision = (a, c)
                break
            if distances[_key(b, c)] == m:
                collision = (b, c)
                break
        if collision is not None and first_collision is None:
            x, y = collision
            first_collision = {
                "step": len(events),
                "reference_pair": [list(blocks[a]), list(blocks[b])],
                "alternative_pair": [list(blocks[x]), list(blocks[y])],
                "distance": str(m),
            }
        events.append({"left": list(blocks[a]), "right": list(blocks[b]),
                       "distance": str(m), "isolated": collision is None})
        cnew = n + len(events) - 1
        remaining = active - {a, b}
        blocks[cnew] = tuple(sorted(blocks[a] + blocks[b]))
        weights[cnew] = weights[a] + weights[b]
        for c in remaining:
            v = (weights[a] * distances[_key(a, c)] +
                 weights[b] * distances[_key(b, c)]) / weights[cnew]
            distances[_key(cnew, c)] = v
            heapq.heappush(heap, (v, *_key(cnew, c)))
        active = remaining | {cnew}
    return events, first_collision


def output_clades(events):
    return sorted([sorted(e["left"] + e["right"]) for e in events], key=lambda x: (len(x), x))


def certify(raw):
    d = read_matrix(raw)
    trace, collision = _run(d)
    result = {"unique_binary_guide": collision is None, "trace": trace,
              "clades": output_clades(trace)}
    if collision is not None:
        prefix = [(tuple(e["left"]), tuple(e["right"])) for e in trace[:collision["step"]]]
        prefix.append(tuple(tuple(c) for c in collision["alternative_pair"]))
        other, _ = _run(d, prefix)
        result["collision"] = collision
        result["alternative_trace"] = other
        result["alternative_clades"] = output_clades(other)
    return result


def optimal_profiles(p, q):
    """Return one optimum if unique, otherwise two different optimal emissions."""
    a = list(zip(*(row for _, row in p)))
    b = list(zip(*(row for _, row in q)))
    m, n = len(a), len(b)
    blank_a, blank_b = ("-",) * len(p), ("-",) * len(q)
    scores = [[0] * (n + 1) for _ in range(m + 1)]
    ways = [[0] * (n + 1) for _ in range(m + 1)]
    ways[0][0] = 1

    def edges(i, j):
        for di, dj in ((1, 1), (1, 0), (0, 1)):
            if di > i or dj > j:
                continue
            x = a[i-1] if di else blank_a
            y = b[j-1] if dj else blank_b
            delta = sum((0 if u == "-" else 1) if u == v else
                        (-1 if "-" in (u, v) else 0) for u in x for v in y)
            yield scores[i-di][j-dj] + delta, i-di, j-dj, x + y

    for i in range(m + 1):
        for j in range(n + 1):
            if i == j == 0:
                continue
            candidates = list(edges(i, j))
            best = scores[i][j] = max(w for w, *_ in candidates)
            ways[i][j] = min(2, sum(ways[r][s] for w, r, s, _ in candidates if w == best))

    def recover(rank):
        i, j = m, n
        out = [[] for _ in p + q]
        while i or j:
            for w, r, s, col in edges(i, j):
                if w != scores[i][j]:
                    continue
                if rank >= ways[r][s]:
                    rank -= ways[r][s]
                    continue
                for row, value in zip(out, col):
                    row.append(value)
                i, j = r, s
                break
            else:
                raise AssertionError("invalid traceback rank")
        return tuple(sorted((k, "".join(reversed(row))) for (k, _), row in zip(p + q, out)))

    return tuple(recover(rank) for rank in range(ways[m][n]))


def restrict_rows(profile, block):
    rows = [(k, row) for k, row in profile if k in block]
    keep = [j for j in range(len(rows[0][1])) if any(row[j] != "-" for _, row in rows)]
    return tuple((k, "".join(row[j] for j in keep)) for k, row in rows)


def alignment_test(raw, sequences):
    """Compare labelled alignments over all guide choices and all optimal paths."""
    from itertools import combinations
    from functools import lru_cache

    d = read_matrix(raw)
    if (not isinstance(sequences, (list, tuple)) or len(sequences) != len(d)
            or any(not isinstance(row, str) or "-" in row for row in sequences)):
        raise ValueError("provide one ungapped string per matrix row")
    initial = tuple((i,) for i in range(len(d)))

    @lru_cache(None)
    def distance(a, b):
        return sum((d[i][j] for i in a for j in b), Fraction()) / (len(a)*len(b))

    def choices(part):
        pairs = list(combinations(part, 2))
        minimum = min(distance(a, b) for a, b in pairs)
        return [(a, b) for a, b in pairs if distance(a, b) == minimum]

    def merged(a, b):
        return tuple(sorted(a + b))

    def one_output(trace):
        current = {(i,): ((i, seq),) for i, seq in enumerate(sequences)}
        for a, b in trace:
            current[merged(a, b)] = optimal_profiles(current.pop(a), current.pop(b))[0]
        return next(iter(current.values()))

    def pairs(trace):
        return [tuple(sorted((tuple(e["left"]), tuple(e["right"])))) for e in trace]

    def hierarchy(trace):
        return {merged(a, b) for a, b in trace}

    guide = certify(raw)
    first = pairs(guide["trace"])
    y = one_output(first)
    result = {"stable": True, "distinct_guides_and_outputs": False,
              "reference": {"trace": first, "rows": y}}

    @lru_cache(None)
    def projected(c):
        return restrict_rows(y, c)

    pending = [(initial, [])]
    seen = {initial}
    checked = set()
    while pending:
        part, prefix = pending.pop()
        if len(part) == 1:
            continue
        for a, b in choices(part):
            u = merged(a, b)
            step = prefix + [(a, b)]
            rest = [c for c in part if c not in (a, b)]
            nxt = tuple(sorted(rest + [u]))
            if (a, b) not in checked:
                checked.add((a, b))
                options = optimal_profiles(projected(a), projected(b))
                other = next((v for v in options if v != projected(u)), None)
                if other is not None:
                    current = {c: projected(c) for c in rest}
                    current[u] = other
                    while len(current) > 1:
                        left, right = choices(tuple(sorted(current)))[0]
                        current[merged(left, right)] = optimal_profiles(
                            current.pop(left), current.pop(right))[0]
                        step.append((left, right))
                    z = next(iter(current.values()))
                    assert z != y
                    result.update(stable=False, failing_pair=(a, b),
                                  alternative={"trace": step, "rows": z})
                    if not guide["unique_binary_guide"]:
                        result["distinct_guides_and_outputs"] = True
                        if hierarchy(first) != hierarchy(step):
                            result["witness_pair"] = ["reference", "alternative"]
                        else:
                            extra = pairs(guide["alternative_trace"])
                            rows = one_output(extra)
                            result["other_guide"] = {"trace": extra, "rows": rows}
                            result["witness_pair"] = [
                                "other_guide", "reference" if rows != y else "alternative"]
                    return result
            if nxt not in seen:
                seen.add(nxt)
                pending.append((nxt, step))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON with matrix and optional sequences")
    args = parser.parse_args()
    with open(args.input, encoding="utf-8") as f:
        data = json.load(f)
    result = certify(data["matrix"])
    if "sequences" in data:
        result["alignment"] = alignment_test(data["matrix"], data["sequences"])
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
