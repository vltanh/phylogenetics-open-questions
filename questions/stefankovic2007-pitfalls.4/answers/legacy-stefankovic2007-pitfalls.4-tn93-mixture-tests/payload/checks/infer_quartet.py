#!/usr/bin/env python3
"""Three linear TN93/HKY quartet tests, exact for rational pattern frequencies.

The shared stationary composition is either supplied or estimated from pooled
leaf counts with a half-count per base. Scores are diagnostics, not p-values.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path

STATES = "AGCT"
PATTERNS = tuple("".join(s) for s in product(STATES, repeat=4))
SPLITS = ("12|34", "13|24", "14|23")
PAIRS = ((0, 1), (0, 2), (0, 3))


def contrasts(pi):
    if len(pi) != 4 or any(x <= 0 for x in pi) or sum(pi) != 1:
        raise ValueError("pi must contain four positive AGCT frequencies summing to one")
    return (1/pi[0], -1/pi[1], F(0), F(0)), (F(0), F(0), 1/pi[2], -1/pi[3])


def scores(law, pi):
    """Accept an exact probability table; allow signed tables for algebra audits."""
    u, v = contrasts(pi)
    result = []
    for pair in PAIRS:
        total = F(0)
        for pattern, probability in law.items():
            term = probability
            for leaf, state in enumerate(pattern):
                term *= (u if leaf in pair else v)[STATES.index(state)]
            total += term
        result.append(total)
    return tuple(result)


def validate_counts(counts):
    if not isinstance(counts, dict):
        raise ValueError("counts must be a JSON object mapping four-base patterns to integers")
    for pattern, count in counts.items():
        if pattern not in PATTERNS or isinstance(count, bool) or not isinstance(count, int) or count < 0:
            raise ValueError(f"invalid pattern/count: {pattern!r}, {count!r}")
    if sum(counts.values()) == 0:
        raise ValueError("at least one unambiguous site is required")


def pooled_composition(counts, pseudocount=F(1, 2)):
    total = sum(counts.values())
    return tuple((sum(c * p.count(s) for p, c in counts.items()) + pseudocount)
                 / (4 * total + 4 * pseudocount) for s in STATES)


def infer(counts, pi=None):
    validate_counts(counts)
    total = sum(counts.values())
    estimated = pi is None
    if estimated:
        pi = pooled_composition(counts)
    pi = tuple(F(x) for x in pi)
    values = scores({p: F(c, total) for p, c in counts.items()}, pi)
    best = max(values)
    winners = [s for s, x in zip(SPLITS, values) if x == best]
    ordered = sorted(values, reverse=True)
    approximate = []
    for value in values:
        try:
            approximate.append(float(value))
        except OverflowError:
            approximate.append(None)
    return {
        "sites": total,
        "state_order": STATES,
        "composition_source": "pooled, half-count smoothing" if estimated else "supplied",
        "pi_exact": [str(x) for x in pi],
        "scores_exact": dict(zip(SPLITS, map(str, values))),
        "scores": dict(zip(SPLITS, approximate)),
        "approximation_note": "A null approximate score means float overflow; exact scores and maximizers remain valid.",
        "maximizers": winners,
        "gap_exact": str(ordered[0] - ordered[1]),
        "interpretation": "Largest score estimates the quartet; scores and gap are not confidence levels.",
    }


def fasta_counts(path):
    names, sequences = [], []
    for line in Path(path).read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        if line.startswith(">"):
            names.append(line[1:])
            sequences.append("")
        elif not sequences:
            raise ValueError("FASTA sequence precedes its header")
        else:
            sequences[-1] += line.upper()
    if len(sequences) != 4 or len({len(s) for s in sequences}) != 1:
        raise ValueError("FASTA must contain exactly four sequences of equal length")
    counts, skipped = Counter(), 0
    for site in zip(*sequences):
        if all(s in STATES for s in site):
            counts["".join(site)] += 1
        else:
            skipped += 1
    return dict(counts), names, skipped


def main():
    parser = ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--counts", help="JSON pattern-count table, taxa in positions 1,2,3,4")
    source.add_argument("--fasta", help="four equal-length FASTA sequences; ambiguous sites skipped")
    parser.add_argument("--pi", help="optional four positive frequencies, comma-separated in AGCT order")
    args = parser.parse_args()
    try:
        if args.fasta:
            counts, names, skipped = fasta_counts(args.fasta)
        else:
            counts = json.loads(Path(args.counts).read_text())
            names, skipped = None, None
        result = infer(counts, None if args.pi is None else tuple(F(x) for x in args.pi.split(",")))
        if names is not None:
            result.update(taxa=names, skipped_ambiguous_sites=skipped)
        print(json.dumps(result, indent=2))
    except (ValueError, TypeError, ZeroDivisionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
