#!/usr/bin/env python3
"""Independent exact checks and a balanced-history count evaluator.

Direct map enumeration is independent of the extended-history recurrence.
No Lean compiler, network request or third-party dependency is used.
"""
from functools import lru_cache
from itertools import product
from pathlib import Path
import argparse
import json
import math


@lru_cache(None)
def internal_nodes(height):
    return tuple(w for d in range(height) for w in product((0, 1), repeat=d))


def above(u, v):
    return v[:len(u)] == u


def is_history(height, mapping):
    ns = internal_nodes(height)
    return all(above(mapping[v], v) for v in ns) and all(
        not above(u, v) or above(mapping[u], mapping[v]) for u in ns for v in ns
    )


def direct_histories(height):
    ns = internal_nodes(height)
    choices = [[v[:d] for d in range(len(v) + 1)] for v in ns]
    candidates = 0
    valid = []
    for values in product(*choices):
        candidates += 1
        mapping = dict(zip(ns, values))
        if is_history(height, mapping):
            valid.append(mapping)
    return candidates, valid


@lru_cache(None)
def extended_histories(height, levels):
    """Rosenberg's published extended-history recurrence, specialized."""
    if height == 0:
        return 1
    return sum(extended_histories(height - 1, j + 1) ** 2
               for j in range(1, levels + 1))


@lru_cache(None)
def heap_count(height, levels):
    if height == 0:
        return 1
    return sum(heap_count(height - 1, j) ** 2 for j in range(1, levels + 1))


@lru_cache(None)
def hook(height):
    if height == 0:
        return 1
    return (2 ** height - 1) * hook(height - 1) ** 2


def heap_labelings(height, levels):
    if height == 0:
        yield {}
        return
    for root in range(levels):
        children = list(heap_labelings(height - 1, root + 1))
        for left, right in product(children, repeat=2):
            yield {(): root, **{(0,) + u: v for u, v in left.items()},
                   **{(1,) + u: v for u, v in right.items()}}


def patch(cut, core, forest):
    height = cut + core
    prefixes = list(product((0, 1), repeat=cut))
    blocks = dict(zip(prefixes, forest))
    return {v: (() if len(v) < cut else
                v[:cut - blocks[v[:cut]][v[cut:]]])
            for v in internal_nodes(height)}


def normalized_log_history(height):
    """Floating log-space recurrence for illustration at large heights.

    Returns log(H_h)/2^h; not a certified interval computation.
    """
    previous = [0.0] * (height + 3)
    for level in range(1, height + 1):
        current = [0.0] * (height - level + 3)
        accum = -math.inf
        for k in range(1, height - level + 2):
            term = math.ldexp(previous[k + 1], level)
            larger, smaller = max(accum, term), min(accum, term)
            accum = larger + math.log1p(math.exp(smaller - larger))
            current[k] = math.ldexp(accum, -level)
        previous = current
    return previous[1] if height else 0.0


def run_checks():
    checks = {"direct_map_candidates": 0, "direct_histories": 0,
              "upper_encodings": 0, "literal_patch_maps": 0,
              "hook_sandwich_instances": 0, "heap_cut_instances": 0,
              "history_sandwich_instances": 0, "shifted_power_sum_instances": 0}
    exact_small = {}
    for h in range(4):
        candidates, histories = direct_histories(h)
        checks["direct_map_candidates"] += candidates
        checks["direct_histories"] += len(histories)
        assert len(histories) == extended_histories(h, 1)
        exact_small[str(h)] = len(histories)
        seen = set()
        for mapping in histories:
            labels = {u: h - 1 - len(v) for u, v in mapping.items()}
            assert all(0 <= x < h for x in labels.values())
            assert all(not above(u, v) or labels[v] <= labels[u]
                       for u in labels for v in labels)
            signature = tuple(labels[v] for v in internal_nodes(h))
            assert signature not in seen
            seen.add(signature)
            checks["upper_encodings"] += 1
    for h in range(4):
        for core in range(h + 1):
            cut = h - core
            heaps = list(heap_labelings(core, cut + 1))
            assert len(heaps) == heap_count(core, cut + 1)
            seen = set()
            for forest in product(heaps, repeat=2 ** cut):
                mapping = patch(cut, core, forest)
                assert is_history(h, mapping)
                signature = tuple(mapping[v] for v in internal_nodes(h))
                assert signature not in seen
                seen.add(signature)
                checks["literal_patch_maps"] += 1
    for t in range(8):
        m = 2 ** t - 1
        for k in range(13):
            assert k ** m <= hook(t) * heap_count(t, k) <= (k + t) ** m
            checks["hook_sandwich_instances"] += 1
    for height in range(11):
        history = extended_histories(height, 1)
        for t in range(height + 1):
            c = height - t
            z = 2 ** c
            m = 2 ** t - 1
            assert heap_count(height, height) <= (
                height ** (z - 1) * heap_count(t, height) ** z)
            checks["heap_cut_instances"] += 1
            middle = hook(t) ** z * history
            assert (c + 1) ** (m * z) <= middle <= (
                height ** (z - 1) * (height + t) ** (m * z))
            checks["history_sandwich_instances"] += 1
    for k, s, p in product(range(13), range(7), range(10)):
        assert (p + 1) * sum((j + s) ** p for j in range(k)) <= (k + s) ** (p + 1)
        checks["shifted_power_sum_instances"] += 1
    kappa = sum(math.log(2 ** j - 1) / 2 ** j for j in range(1, 80))
    benchmarks = []
    for height in (4, 8, 16, 32, 64, 128, 256, 512):
        value = normalized_log_history(height)
        if height <= 8:
            assert abs(value - math.log(extended_histories(height, 1)) / 2 ** height) < 1e-12
        t = height.bit_length() - 1
        assert abs(value - math.log(height) + kappa) <= 4 * (t + 1) / height
        benchmarks.append({"height": height, "log_H_per_leaf": value,
                           "H_root_per_height": math.exp(value) / height,
                           "normalized_log_error": value - math.log(height) + kappa,
                           "proved_error_bound": 4 * (t + 1) / height})
    return {"status": "passed", "checks": checks,
            "small_counts_by_height": exact_small,
            "kappa_approx": kappa, "C_approx": math.exp(-kappa),
            "benchmarks": benchmarks,
            "note": "Core checks use exact integers and literal maps. Large-height benchmark logarithms are illustrative floating calculations, not interval certificates. Lean was not compiled."}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    parser.add_argument("--height", type=int)
    args = parser.parse_args()
    if args.height is not None:
        if not 0 <= args.height <= 12:
            parser.error("exact --height must be between 0 and 12")
        value = extended_histories(args.height, 1)
        result = {"height": args.height, "taxa": 2 ** args.height,
                  "histories": str(value)}
    else:
        result = run_checks()
    rendered = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(rendered)
    print(rendered)


if __name__ == "__main__":
    main()
