"""Time matched edge-pair scans and seeded search on reproducible symbolic matrices."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
from random import Random
from statistics import median

from linked_dp import pattern_runs
from verify import build, decoded, invoke, temporary, valid_displays


def example(n, length, structured):
    """Symbolic background rows with row zero taking alternating quarter blocks."""
    rng = Random(1653 + n)
    if structured:
        rows = [[rng.randrange(4) for _ in range(length)]]
        while len(rows) < n:
            rows = [[(x + (rng.randrange(1, 4) if rng.randrange(16) == 0 else 0)) % 4
                     for x in row] for row in rows for _ in range(2)]
        rows = rows[:n]
    else:
        rows = [[rng.randrange(4) for _ in range(length)] for _ in range(n)]
    rows[0] = [rows[-1 if (4*i//length) % 2 else 1][i] for i in range(length)]
    return list(zip(*rows))


def rescore(n, columns, alpha, result):
    """Recompute site costs on each explicit display without using edge lookup."""
    answer = decoded(result)
    displays = valid_displays(n, answer, len(columns))
    score, _, _, history = answer
    full = (1 << len(columns)) - 1
    masks = [[0]*4 for _ in range(n)]
    for i, col in enumerate(columns):
        for x, c in enumerate(col):
            masks[x][c] |= 1 << i

    def evaluate(tree):
        if isinstance(tree, int):
            return masks[tree], []
        left, a = evaluate(tree[0])
        right, b = evaluate(tree[1])
        common = [x & y for x, y in zip(left, right)]
        change = full ^ (common[0] | common[1] | common[2] | common[3])
        states = [v | ((x | y) & change) for v, x, y in zip(common, left, right)]
        return states, [*a, *b, change]

    active = sum(k << i for i, k in enumerate(history))
    costs = [evaluate(t)[1] for t in displays]
    mutations = sum((z & select).bit_count()
                    for row, select in zip(costs, (full ^ active, active)) for z in row)
    changes = sum(x != y for x, y in zip(history, history[1:]))
    assert score == mutations + alpha*changes
    assert score <= result["seed"] <= result["mst"]
    assert n * result["mst"] <= 2 * (n-1) * mutations
    return changes


def benchmark(binary, n, length, structured, repeats, width):
    columns = example(n, length, structured)
    alpha = Fraction(3, 4)
    patterns, _, _ = pattern_runs(columns)
    common = {"n": n, "length": length, "kind": "branch" if structured else "uniform",
              "patterns": len(set(patterns)), "rows": len(set(zip(*columns)))}
    flags = [] if width is None else ["--width", width]
    for stride in (1, 16):
        scan = invoke(binary, n, columns, alpha,
                      "--bench", repeats, "--stride", stride, *flags)
        print(json.dumps({**common, "stride": stride, **scan}, sort_keys=True), flush=True)
        if stride == 1:
            search = invoke(binary, n, columns, alpha, "--all-pairs", "--cuts", 1, *flags)
            assert search["value"] == scan["value"]
            rescore(n, columns, alpha, search)

    times = []
    witness = None
    for _ in range(repeats):
        candidate = invoke(binary, n, columns, alpha, *flags)
        times.append(candidate.pop("seconds"))
        if witness is None:
            witness = candidate
        assert witness == candidate
    changes = rescore(n, columns, alpha, witness)
    summary = {k: witness[k] for k in ("cuts", "pairs", "seed", "mst", "den", "value")}
    print(json.dumps({**common, **summary, "changes": changes, "search": median(times)},
                     sort_keys=True), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path)
    parser.add_argument("--size", type=int, nargs="+", default=[128, 512])
    parser.add_argument("--length", type=int, default=1000)
    parser.add_argument("--width", type=int)
    parser.add_argument("--repeats", type=int, default=5)
    args = parser.parse_args()
    if min(args.size) < 4 or args.length < 1 or args.repeats <= 0 or args.repeats % 2 == 0:
        parser.error("Use n >= 4, a positive length and an odd positive repetition count")
    with temporary() as folder:
        exe = args.binary.resolve() if args.binary else build(folder)
        for n in args.size:
            for structured in (False, True):
                benchmark(exe, n, args.length, structured, args.repeats, args.width)
