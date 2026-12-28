"""Fit one unconstrained distribution on the displayed trees across all sites.

Each entry of sites maps tree labels to integer mutation counts. The alphabet
size is states. A solution records each optimal distribution and one witnessing
site assignment for that distribution.
"""

import argparse
import json
from fractions import Fraction as F
from math import prod
from pathlib import Path


def fit_shared(states, sites):
    if type(states) is not int or states < 2:
        raise ValueError("Use an alphabet with at least two states.")
    if not sites or not sites[0]:
        raise ValueError("Supply a nonempty site and display set.")
    labels = tuple(sorted(sites[0]))
    if any(not isinstance(b, str) for b in labels):
        raise ValueError("Use string display labels.")
    for site in sites:
        if tuple(sorted(site)) != labels:
            raise ValueError("The display set must be common to all sites.")
        if any(type(p) is not int or p < 0 for p in site.values()):
            raise ValueError("Every score must be a nonnegative integer.")
    m = len(sites)
    layers = [{(0,) * len(labels): (0, None, None)}]
    for site in sites:
        best = {}
        for counts, (score, _, _) in layers[-1].items():
            for j, label in enumerate(labels):
                key = (*counts[:j], counts[j] + 1, *counts[j + 1 :])
                value = score + site[label]
                if key not in best or value < best[key][0]:
                    best[key] = (value, counts, label)
        layers.append(best)
    scores = {
        counts: F(prod(n**n for n in counts if n), m**m * states ** (score + m))
        for counts, (score, _, _) in layers[-1].items()
    }
    optimum = max(scores.values())
    answers = []
    for counts, value in scores.items():
        if value != optimum:
            continue
        path = []
        key = counts
        for layer in reversed(layers[1:]):
            _, key, label = layer[key]
            path.append(label)
        answers.append(
            {
                "weights": {b: str(F(k, m)) for b, k in zip(labels, counts)},
                "assignment": list(reversed(path)),
                "mutations": layers[-1][counts][0],
            }
        )
    return {"profile_likelihood": str(optimum), "fits": answers}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    data = json.loads(parser.parse_args().input.read_text())
    print(json.dumps(fit_shared(data["states"], data["sites"]), indent=2))


if __name__ == "__main__":
    main()
