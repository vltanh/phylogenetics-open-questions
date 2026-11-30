#!/usr/bin/env python3
"""Exact column-symmetry tests for four-taxon, arbitrarily encoded characters.

Input JSON is {"loci": [[[state_a,state_b,state_c,state_d], ...], ...]}.
The default randomization swaps the chosen two taxa in each *whole locus*.
With --units sites, every site is an independent randomization unit; this
requires the corresponding independence/symmetry assumption.
Only Python's standard library is used. No p-value is approximated.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from math import comb
from pathlib import Path
import sys


def contrast_rows(loci, swap=(2, 3)):
    """Sparse integer contrasts, with arbitrary JSON scalar state labels."""
    a, b = swap
    if not (0 <= a < 4 and 0 <= b < 4 and a != b):
        raise ValueError("swap positions must be distinct members of 0,1,2,3")
    rows = []
    for locus in loci:
        row = Counter()
        for site in locus:
            if len(site) != 4:
                raise ValueError("every site must contain exactly four state labels")
            # JSON's canonical encoding gives one common, arbitrary total order.
            p = tuple(json.dumps(x, sort_keys=True, separators=(",", ":")) for x in site)
            q = list(p)
            q[a], q[b] = q[b], q[a]
            q = tuple(q)
            if p == q:
                continue
            key = min(p, q)
            row[key] += 1 if p == key else -1
        rows.append({k: v for k, v in row.items() if v})
    return rows


def score_rows(rows):
    total = Counter()
    for row in rows:
        total.update(row)
    return sum(abs(v) for v in total.values())


def energy_certificate(rows):
    """Conservative p-value upper bound in linear sparse-contrast work.

    The dimension is the union of nonzero row supports, which is unchanged
    by every whole-locus sign flip. Never use only the pooled support here.
    """
    dimensions = len({key for row in rows for key in row})
    energy = sum(value * value for row in rows for value in row.values())
    observed = score_rows(rows)
    bound = min(Fraction(1), Fraction(dimensions * energy, observed * observed)) if observed else Fraction(1)
    return {"certificate_p_value": str(bound), "certificate_p_value_float": float(bound),
            "coordinates": dimensions, "contrast_energy": energy,
            "raw_count_statistic": observed, "calibration": "conservative_energy_certificate",
            "is_exact_p_value": False}


def exact_locus_histogram(rows, max_states=2_000_000):
    """Return {integer L1 score: number of equally likely sign vectors}.

    Zero rows still double all counts, so the denominator is always 2**L.
    States have arbitrary-precision integer multiplicities. The explicit
    resource limit raises an error; it never truncates the distribution.
    """
    keys = sorted({key for row in rows for key in row})
    zero = (0,) * len(keys)
    states = {zero: 1}
    peak = 1
    for row in rows:
        v = tuple(row.get(k, 0) for k in keys)
        nxt = Counter()
        for z, multiplicity in states.items():
            nxt[tuple(x + y for x, y in zip(z, v))] += multiplicity
            nxt[tuple(x - y for x, y in zip(z, v))] += multiplicity
        if len(nxt) > max_states:
            raise RuntimeError(
                f"exact DP needs {len(nxt)} states, exceeding --max-states {max_states}; "
                "no approximate result has been returned"
            )
        states = nxt
        peak = max(peak, len(states))
    hist = Counter()
    for z, multiplicity in states.items():
        hist[sum(abs(x) for x in z)] += multiplicity
    assert sum(hist.values()) == 2 ** len(rows)
    return dict(sorted(hist.items())), {"coordinates": len(keys), "peak_states": peak}


def exact_site_histogram(rows):
    """Folded-binomial convolution, quadratic arithmetic in informative sites."""
    orbits = Counter()
    fixed = 0
    for row in rows:
        if not row:
            fixed += 1
            continue
        if len(row) != 1 or abs(next(iter(row.values()))) != 1:
            raise ValueError("site calibration requires singleton-site contrasts")
        orbits[next(iter(row))] += 1
    hist = {0: 1}
    for r in orbits.values():
        factor = Counter()
        for u in range(r + 1):
            factor[abs(2 * u - r)] += comb(r, u)
        nxt = Counter()
        for a, x in hist.items():
            for b, y in factor.items():
                nxt[a + b] += x * y
        hist = nxt
    # Swapping a fixed site gives two identical observations, both counted.
    hist = {s: c * 2 ** fixed for s, c in hist.items()}
    assert sum(hist.values()) == 2 ** len(rows)
    return dict(sorted(hist.items())), {"coordinates": len(orbits), "fixed_sites": fixed}


def analyze(loci, swap=(2, 3), units="loci", threshold=None, max_states=2_000_000,
            method="exact"):
    if units == "sites":
        units_data = [[p] for locus in loci for p in locus]
    elif units == "loci":
        units_data = loci
    else:
        raise ValueError("units must be 'loci' or 'sites'")
    rows = contrast_rows(units_data, swap)
    observed = score_rows(rows)
    if method == "certified":
        if threshold is not None:
            raise ValueError("--threshold is available only with --method exact")
        return {"swap": list(swap), "units": units, "unit_count": len(rows),
                "sites": sum(map(len, loci)), **energy_certificate(rows)}
    if method != "exact":
        raise ValueError("method must be exact or certified")
    if units == "sites":
        hist, stats = exact_site_histogram(rows)
    else:
        hist, stats = exact_locus_histogram(rows, max_states)
    cutoff = observed if threshold is None else threshold
    numerator = sum(c for s, c in hist.items() if s >= cutoff)
    denominator = 2 ** len(rows)
    tail = Fraction(numerator, denominator)
    total_sites = sum(len(locus) for locus in loci)
    answer = {
        "swap": list(swap), "units": units, "unit_count": len(rows),
        "sites": total_sites, "raw_count_statistic": observed,
        "raw_frequency_statistic": str(Fraction(observed, total_sites)) if total_sites else None,
        "threshold": cutoff, "tail_count": numerator, "sign_count": denominator,
        "tail_probability": str(tail), "tail_probability_float": float(tail),
        "is_observed_p_value": threshold is None,
        "histogram": hist, **stats,
    }
    return answer


def graph_alignment(n, edges):
    """MAX-CUT encoding, padded to |E| sites in every vertex/locus.

    Edge e has canonical representative (e+2,0,0,1), and its opposite
    orientation is (e+2,0,1,0). Nonincident entries use (0,0,0,0).
    """
    if n < 0:
        raise ValueError("negative vertex count")
    loci = [[] for _ in range(n)]
    for e, (u, v) in enumerate(edges):
        if not (0 <= u < n and 0 <= v < n and u != v):
            raise ValueError("each edge must join two distinct valid vertices")
        for x in range(n):
            loci[x].append([e + 2, 0, 0, 1] if x == u else
                           [e + 2, 0, 1, 0] if x == v else [0, 0, 0, 0])
    return {"loci": loci}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--units", choices=("loci", "sites"), default="loci")
    parser.add_argument("--swap", nargs=2, type=int, default=(2, 3), metavar=("I", "J"))
    parser.add_argument("--all-pairs", action="store_true")
    parser.add_argument("--threshold", type=int)
    parser.add_argument("--max-states", type=int, default=2_000_000)
    parser.add_argument("--method", choices=("exact", "certified"), default="exact")
    args = parser.parse_args(argv)
    data = json.loads(args.input.read_text())
    if not isinstance(data, dict) or not isinstance(data.get("loci"), list):
        raise ValueError("input must be an object with a 'loci' array")
    swaps = list(combinations(range(4), 2)) if args.all_pairs else [tuple(args.swap)]
    results = [analyze(data["loci"], pair, args.units, args.threshold, args.max_states, args.method)
               for pair in swaps]
    print(json.dumps(results if args.all_pairs else results[0], indent=2))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, RuntimeError, OSError) as error:
        print(f"error: {error}", file=sys.stderr)
        raise SystemExit(2)
