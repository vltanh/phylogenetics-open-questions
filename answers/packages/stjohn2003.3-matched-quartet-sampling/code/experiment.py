"""Matched JC69 quartet simulation with fixed NJ and multistart likelihood rules."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, product
import json
from math import sqrt

import numpy as np
import scipy
from scipy.optimize import minimize


SPLITS = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))
PAIRS = tuple(combinations(range(4), 2))
PAIR_INDICES = tuple(tuple(PAIRS.index(tuple(sorted(p))) for p in (s[:2], s[2:]))
                     for s in SPLITS)
MASKS = ((np.arange(32)[:, None] >> np.arange(5)) & 1).astype(bool)


def canonical_pattern(pattern):
    states = {}
    return tuple(states.setdefault(x, len(states)) for x in pattern)


ALL = tuple(product(range(4), repeat=4))
CLASSES = tuple(sorted({canonical_pattern(x) for x in ALL}))
MULTIPLICITY = np.array([sum(canonical_pattern(x) == c for x in ALL) for c in CLASSES])
MISMATCHES = np.array([[x[a] != x[b] for a, b in PAIRS] for x in CLASSES])


def binary_characters(x, a):
    return (-1) ** sum((i & j).bit_count() for i, j in zip(x, a))


def polynomial(split):
    """Coefficients for the 15 JC pattern-class probabilities from Fourier inversion."""
    pattern_terms = np.zeros((len(CLASSES), 32))
    for frequencies in ALL:
        a, b, c, d = frequencies
        if a ^ b ^ c ^ d:
            continue
        nonzero = tuple(q != 0 for q in frequencies) + (
            frequencies[split[0]] != frequencies[split[1]],)
        mask = sum(1 << i for i, bit in enumerate(nonzero) if bit)
        for i, rep in enumerate(CLASSES):
            pattern_terms[i, mask] += binary_characters(rep, frequencies)
    return (MULTIPLICITY[:, None] / 256) * pattern_terms


POLYNOMIALS = tuple(polynomial(split) for split in SPLITS)


def path_matrix(split):
    first, last = set(split[:2]), set(split[2:])
    return np.array([[a == i or b == i for i in range(4)]
                     + [(a in first and b in last) or (a in last and b in first)]
                     for a, b in PAIRS], dtype=float)


PATHS = tuple(path_matrix(split) for split in SPLITS)


def arm_counts(n, rng):
    counts = np.ones(5, dtype=int)
    total = 5
    for k in range(4, n):
        edge = rng.integers(2 * k - 3)
        if edge < total:
            counts[np.searchsorted(np.cumsum(counts), edge, side="right")] += 1
            total += 1
    return counts


def p_and_gradient(r, coefficients, derivative):
    factors = np.where(MASKS, r, 1)
    powers = factors.prod(axis=1)
    p = coefficients @ powers
    if not derivative:
        return p
    left = np.cumprod(factors, axis=1)
    right = np.cumprod(factors[:, ::-1], axis=1)[:, ::-1]
    column = np.ones((len(powers), 1))
    dp = np.hstack((column, left[:, :-1])) * np.hstack((right[:, 1:], column)) * MASKS
    return p, coefficients @ dp


def objective(r, coefficients, empirical):
    probabilities, derivative = p_and_gradient(r, coefficients, True)
    floor = 1e-15
    safe = np.maximum(probabilities, floor)
    weights = np.where(probabilities > floor, empirical / safe, 0)
    return -empirical @ np.log(safe), -weights @ derivative


def likelihood_scores(empirical, corrected, starts):
    scores = []
    for poly, paths in zip(POLYNOMIALS, PATHS):
        fitted = np.linalg.lstsq(paths, corrected, rcond=None)[0]
        distance_start = np.exp(-4 / 3 * np.clip(fitted, 1e-6, 40))
        initial = [distance_start, (.8,) * 5, (.25, .25, .25, .25, .6),
                   (.998, .998, .998, .998, .997)]
        if starts == 8:
            initial += [(.45,) * 5, (.96,) * 5, (.05, .05, .05, .05, .98),
                        (.7, .7, .7, .7, .05)]
        results = (minimize(objective, start, args=(poly, empirical),
                            method="L-BFGS-B", jac=True, bounds=[(0, 1 - 1e-8)] * 5,
                            options={"gtol": 1e-8, "ftol": 1e-12, "maxiter": 130})
                   for start in initial)
        scores.append(-min(fit.fun for fit in results))
    return np.array(scores)


def credit(scores, truth, tolerance):
    best = scores.max() - scores <= tolerance
    return int(best[truth]) / best.sum()


def trial(n, scale, sites, rng, starts, length_control):
    counts = arm_counts(n, rng)
    lengths = np.array([rng.integers(1, 1001, count).sum() * scale for count in counts])
    if length_control:
        direct = rng.integers(1, 1001, 5)
        lengths = lengths.sum() * direct / direct.sum()
    truth = rng.integers(3)
    p = p_and_gradient(np.exp(-4 / 3 * lengths), POLYNOMIALS[truth], False)
    p = np.maximum(p, 0)
    p /= p.sum()
    empirical = rng.multinomial(sites, p) / sites
    r = 1 - 4 / 3 * (empirical @ MISMATCHES)
    finite = np.all(r > 0)
    completed = np.maximum(r, 1 / (3 * sites))
    d = -.75 * np.log(completed)
    nj = credit(np.array([-(d[a] + d[b]) for a, b in PAIR_INDICES]), truth, 1e-12)
    ml = credit(likelihood_scores(empirical, d, starts), truth, 1e-7)
    return nj, ml, float(finite), lengths.sum()


def batch(args):
    n, scale, sites, seeds, starts, length_control = args
    values = [trial(n, scale, sites, np.random.default_rng(seed), starts, length_control)
              for seed in seeds]
    return n, scale, length_control, np.array(values)


def summarize(n, scale, length_control, values):
    nj, ml, finite, total_length = values.T
    d = nj - ml
    half = 1.96 * d.std(ddof=1) / sqrt(len(d))
    have = finite.astype(bool)
    return {
        "n": n, "scale": scale, "length_control": length_control, "replicates": len(d),
        "nj": nj.mean(), "ml": ml.mean(), "nj_minus_ml": d.mean(),
        "paired_normal_95_interval": [d.mean() - half, d.mean() + half],
        "positive_correction_fraction": finite.mean(),
        "finite_only_nj_minus_ml": d[have].mean() if have.any() else None,
        "mean_total_quartet_length": total_length.mean(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replicates", type=int, default=1024)
    parser.add_argument("--sites", type=int, default=500)
    parser.add_argument("--seed", type=int, default=20030601)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--starts", type=int, choices=(4, 8), default=4)
    parser.add_argument("--short", action="store_true", help="Use only the direct and n=40 high-rate comparison")
    parser.add_argument("--length-control", action="store_true",
                        help="Use direct proportions rescaled to the n=40 induced total")
    args = parser.parse_args()
    if args.short and args.length_control:
        parser.error("--short and --length-control are mutually exclusive")
    if args.replicates <= 1 or args.sites <= 0 or args.workers <= 0:
        parser.error("replicates must exceed one, and sites and workers must be positive")
    design = [(n, 0.0005, False) for n in (4, 5, 10, 20, 40)]
    design += [(n, scale, False) for scale in (0.0001, 0.000001) for n in (4, 40)]
    design.append((40, 0.0005, True))
    if args.short:
        selected = [design[0], design[4]]
    elif args.length_control:
        selected = [design[-1]]
    else:
        selected = design[:-1]
    seeds = np.random.SeedSequence(args.seed)
    batches = []
    for n, scale, length_control in design:
        replicate_seeds = seeds.spawn(args.replicates)
        if (n, scale, length_control) in selected:
            for i in range(0, len(replicate_seeds), 32):
                batches.append((n, scale, args.sites, replicate_seeds[i:i+32],
                                args.starts, length_control))
    results = {cell: [] for cell in selected}
    if args.workers == 1:
        for n, scale, length_control, values in map(batch, batches):
            results[n, scale, length_control].append(values)
    else:
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            for n, scale, length_control, values in pool.map(batch, batches):
                results[n, scale, length_control].append(values)
    rows = [summarize(*cell, np.concatenate(results[cell])) for cell in selected]
    print(json.dumps({"sites": args.sites, "seed": args.seed, "starts": args.starts,
                      "numpy": np.__version__, "scipy": scipy.__version__, "rows": rows}, indent=2))



if __name__ == "__main__":
    main()
