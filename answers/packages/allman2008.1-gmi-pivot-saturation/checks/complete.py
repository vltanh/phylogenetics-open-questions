"""Complete two missing constant-pattern entries of exact rational tensor data."""

import argparse
import json
from fractions import Fraction
from pathlib import Path


def assignments(side):
    """All binary assignments carried by a mask, with zeros off that side."""
    patterns = [0]
    bit = 1
    while bit <= side:
        if side & bit:
            patterns += [x | bit for x in patterns]
        bit <<= 1
    return patterns


def pivot(rows, cols, data):
    """Find a nonzero 2-by-2 pivot by testing one elimination residual."""
    base = next(((r, c) for r in rows for c in cols if data[r | c]), None)
    if base is None:
        return None
    r0, c0 = base
    first = data[r0 | c0]
    for r in rows:
        for c in cols:
            det = first * data[r | c] - data[r | c0] * data[r0 | c]
            if det:
                return ((r0, r), (c0, c), det)
    return None


def reconstruct(rows, cols, row, col, data):
    """Return the cubic numerator of the appended-corner completion."""
    r0, r1 = rows
    c0, c1 = cols
    left = data[row | c0] * data[r1 | c1] - data[row | c1] * data[r1 | c0]
    right = data[row | c1] * data[r0 | c0] - data[row | c0] * data[r0 | c1]
    return left * data[r0 | col] + right * data[r1 | col]


def compatible(first, second, full):
    return any(not (a & b) and (a | b) != full
               for a in (first, full ^ first) for b in (second, full ^ second))


def complete(n, splits, data):
    """Return the unique completion or a certificate about the selected chart."""
    full = (1 << n) - 1
    if set(data) != set(range(1, full)) or not splits:
        raise ValueError("supply all observed entries and a nonempty split family")
    for mask in splits:
        if not 0 < mask < full or not 2 <= mask.bit_count() <= n - 2:
            raise ValueError("every split must have at least two leaves on each side")
    if any(not compatible(a, b, full) for i, a in enumerate(splits) for b in splits[i + 1 :]):
        raise ValueError("splits must be distinct compatible bipartitions")

    completed = None
    charts = []
    for left in splits:
        rows, cols = assignments(left), assignments(full ^ left)
        chart = pivot(rows[1:-1], cols[1:-1], data)
        if chart is None:
            return {"status": "degenerate", "split": left}
        selected_rows, selected_cols, det = chart
        charts.append((left, selected_rows, selected_cols))
        for r in rows:
            for c in cols:
                key = r | c
                if key in (0, full):
                    continue
                observed = det * data[key]
                expected = reconstruct(selected_rows, selected_cols, r, c, data)
                if observed != expected:
                    return {"status": "violated_minor", "split": left,
                            "rows": (*selected_rows, r), "columns": (*selected_cols, c),
                            "determinant": str(observed - expected)}
        if completed is None:
            numerators = (reconstruct(selected_rows, selected_cols, 0, 0, data),
                          reconstruct(selected_rows, selected_cols, left, full ^ left, data))
            completed = tuple(str(Fraction(v) / det) for v in numerators)
    return {"status": "completed", "constants": completed, "pivots": charts}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("table", type=Path)
    arg = cli.parse_args()
    source = json.loads(arg.table.read_bytes())
    data = {int(k): Fraction(v) for k, v in source["observed"].items()}
    print(json.dumps(complete(source["taxa"], source["splits"], data), indent=2))


if __name__ == "__main__":
    main()
