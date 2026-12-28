#!/usr/bin/env python3
"""Sparse tests of SPIn's global nucleotide-permutation symmetries.

Standard-library reference implementation; arbitrary taxon count. Tests linear
orbit constraints, not membership in the stochastic phylogenetic mixture model.
"""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
import json
import math
from pathlib import Path
import random

DNA = "ACGT"
IDENTITY = (0, 1, 2, 3)
COMPLEMENT = (3, 2, 1, 0)


def compose(a, b):
    return tuple(a[b[i]] for i in range(4))


def closure(generators):
    group = {IDENTITY}
    todo = [IDENTITY]
    while todo:
        a = todo.pop()
        for b in generators:
            c = compose(a, b)
            if c not in group:
                group.add(c)
                todo.append(c)
    return tuple(sorted(group))


GROUPS = {
    "JC": tuple(permutations(range(4))),
    # Centralizer of (A G)(C T), preserving transition/transversion classes.
    "K80": tuple(p for p in permutations(range(4))
                 if compose(p, (2, 3, 0, 1)) == compose((2, 3, 0, 1), p)),
    "K81": closure([(1, 0, 3, 2), (2, 3, 0, 1)]),
    "SSM": closure([COMPLEMENT]),
}


def orbit(pattern, group):
    return tuple(sorted({"".join(DNA[g[DNA.index(x)]] for x in pattern)
                         for g in group}))


def summarize(patterns, model):
    """Return only occupied orbits; missing orbit members remain zero cells."""
    group = GROUPS[model]
    counts = Counter(patterns)
    data = {}
    for pattern, count in counts.items():
        members = orbit(pattern, group)
        key = members[0]
        if key not in data:
            data[key] = {"members": members, "counts": Counter()}
        data[key]["counts"][pattern] += count
    return data


def deviance(data):
    value = 0.0
    for record in data.values():
        counts = record["counts"]
        size, total = len(record["members"]), sum(counts.values())
        value += 2.0 * sum(c * math.log(size * c / total) for c in counts.values())
    return value


def conditional_score(data):
    """Integer with exactly the deviance ordering for fixed orbit totals.

    The conditional constants s_o^N_o/N_o^N_o cancel. No floating-point
    comparison enters the Monte Carlo p-value.
    """
    value = 1
    for record in data.values():
        for count in record["counts"].values():
            value *= count ** count
    return value


def evidence(data, exact=False):
    """Uniform-Dirichlet conditional likelihood ratio. Zero cells cost nothing."""
    if exact:
        value = Fraction(1)
        for record in data.values():
            size = len(record["members"])
            counts = record["counts"]
            total = sum(counts.values())
            numerator = size ** total * math.factorial(size - 1)
            for count in counts.values():
                numerator *= math.factorial(count)
            value *= Fraction(numerator, math.factorial(total + size - 1))
        return value
    value = 0.0
    for record in data.values():
        size = len(record["members"])
        counts = record["counts"]
        total = sum(counts.values())
        value += total * math.log(size) + math.lgamma(size)
        value += sum(math.lgamma(c + 1) for c in counts.values())
        value -= math.lgamma(total + size)
    return value


def monte_carlo_pvalue(data, draws=999, seed=0):
    """Plus-one Monte Carlo conditional p-value; ties count as extreme.

    This computes a random p-value with exact type-I validity, not an exact
    numerical evaluation of the conditional tail probability.
    """
    if draws < 1:
        raise ValueError("draws must be positive")
    rng = random.Random(seed)
    observed = conditional_score(data)
    extreme = 0
    for _ in range(draws):
        simulated = {}
        for key, record in data.items():
            members = record["members"]
            total = sum(record["counts"].values())
            simulated[key] = {"members": members,
                              "counts": Counter(rng.choice(members) for _ in range(total))}
        if conditional_score(simulated) >= observed:
            extreme += 1
    return {"p_value": (1 + extreme) / (draws + 1),
            "extreme_draws": extreme, "draws": draws, "seed": seed}


def stream_evidence(patterns, model):
    """Log evidence at every prefix, with O(number of observed patterns) counts."""
    group = GROUPS[model]
    orbit_counts = Counter()
    pattern_counts = Counter()
    cache = {}
    log_e = 0.0
    for pattern in patterns:
        if pattern not in cache:
            members = orbit(pattern, group)
            key, size = members[0], len(members)
            # Cache only observed strings, not all 4^n possible patterns.
            cache[pattern] = (key, size)
        key, size = cache[pattern]
        log_e += math.log(size * (pattern_counts[pattern] + 1)
                          / (orbit_counts[key] + size))
        pattern_counts[pattern] += 1
        orbit_counts[key] += 1
        yield log_e


def stream_evidence_exact(patterns, model):
    """Exact rational evidence at every prefix, used for all rejection decisions."""
    group = GROUPS[model]
    orbit_counts, pattern_counts, cache = Counter(), Counter(), {}
    value = Fraction(1)
    for pattern in patterns:
        if pattern not in cache:
            members = orbit(pattern, group)
            cache[pattern] = (members[0], len(members))
        key, size = cache[pattern]
        value *= Fraction(size * (pattern_counts[pattern] + 1),
                          orbit_counts[key] + size)
        pattern_counts[pattern] += 1
        orbit_counts[key] += 1
        yield value


def read_fasta(path):
    names, sequences, current = [], [], []
    for line in Path(path).read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        if line.startswith(">"):
            if names:
                sequences.append("".join(current).upper())
            names.append(line[1:])
            current = []
        else:
            if not names:
                raise ValueError("FASTA sequence appears before first header")
            current.append(line)
    if names:
        sequences.append("".join(current).upper())
    if not sequences or len({len(s) for s in sequences}) != 1 or not sequences[0]:
        raise ValueError("FASTA must contain nonempty equal-length sequences")
    if any(set(s) - set(DNA) for s in sequences):
        raise ValueError("Only A,C,G,T are supported; missing data are not silently dropped")
    return names, ["".join(column) for column in zip(*sequences)]


def analyze(patterns, models, draws, seed, alpha):
    result = {"sites": len(patterns),
              "taxa": len(patterns[0]) if patterns else 0,
              "scope": "global nucleotide-permutation symmetry constraints only",
              "alpha": alpha, "models": {}}
    for model in models:
        data = summarize(patterns, model)
        prefix = list(stream_evidence(patterns, model))
        max_log = max([0.0] + prefix)
        threshold = 1 / Fraction(str(alpha))
        first_crossing = next((i for i, value in enumerate(
            stream_evidence_exact(patterns, model), 1) if value >= threshold), None)
        row = {"occupied_orbits": len(data),
               "repeated_orbits": sum(sum(r["counts"].values()) >= 2 for r in data.values()),
               "deviance": deviance(data), "log_evidence": evidence(data),
               "maximum_prefix_log_evidence": max_log,
               "anytime_reject": first_crossing is not None,
               "first_exact_threshold_crossing": first_crossing,
               "decision_arithmetic": "exact rational; logarithms are diagnostic only",
               "conditional_monte_carlo": monte_carlo_pvalue(data, draws, seed)}
        result["models"][model] = row
    result["multiple_models"] = "Per-model guarantees; use alpha/4 for joint four-model error control."
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fasta")
    parser.add_argument("--model", choices=["all"] + list(GROUPS), default="all")
    parser.add_argument("--draws", type=int, default=999)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--alpha", type=float, default=0.05)
    args = parser.parse_args()
    if not 0 < args.alpha < 1:
        parser.error("alpha must be strictly between zero and one")
    _, patterns = read_fasta(args.fasta)
    models = list(GROUPS) if args.model == "all" else [args.model]
    print(json.dumps(analyze(patterns, models, args.draws, args.seed, args.alpha), indent=2))


if __name__ == "__main__":
    main()
