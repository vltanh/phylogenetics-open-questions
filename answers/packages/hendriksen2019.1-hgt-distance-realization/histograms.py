"""Generate or decode exact pairwise displayed-distance laws for serial HGT networks."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path


def pair(i, j):
    return (min(i, j), max(i, j))


def predict(net):
    """Mixture recursion for the pairwise marginals in original label order."""
    tips = list(map(F, net["tips"]))
    order = net.get("order", list(range(len(tips))))
    laws = {}
    for z, stage in enumerate(net["stages"], 1):
        weights = []
        rem = F(1)
        for pulse in stage["pulses"]:
            g = F(pulse["gamma"])
            weights.append((pulse["donor"], F(pulse["depth"]), rem*g))
            rem *= 1-g
        for i in range(z):
            mu = defaultdict(F)
            mu[F(stage["root"])] += rem
            for j, a, w in weights:
                if not w:
                    continue
                if i == j:
                    mu[a] += w
                else:
                    for b, p in laws[pair(i,j)].items():
                        mu[b] += w*p
            laws[i,z] = dict(mu)
    output_tips = [F(0)] * len(tips)
    for i, u in enumerate(tips):
        output_tips[order[i]] = u
    return {"tips": output_tips, "pairs": [
        {"i": min(order[i], order[j]), "j": max(order[i], order[j]),
         "atoms": sorted((tips[i]+tips[j]-2*b, p) for b,p in mu.items() if p)}
        for (i,j), mu in laws.items()]}


def decode(data):
    """Recover backbone, contact depths, directions and hazards up to the basal choice."""
    n = len(data["tips"]) if "tips" in data else int(data["n"])
    tips = list(map(F, data.get("tips", [0]*n)))
    if n < 2:
        raise ValueError("At least two taxa are required")
    laws = {}
    for spec in data["pairs"]:
        i, j = spec["i"], spec["j"]
        if not 0 <= i < j < n or (i,j) in laws:
            raise ValueError("Expected each indexed pair exactly once, with i < j")
        mu = {}
        for distance, prob in spec["atoms"]:
            d, p = F(distance), F(prob)
            b = (tips[i]+tips[j]-d)/2
            if b in mu or p <= 0 or b >= min(tips[i], tips[j]):
                raise ValueError("Invalid distance support or probability")
            mu[b] = p
        if sum(mu.values()) != 1:
            raise ValueError("The probabilities of each histogram must sum to one")
        laws[i,j] = mu
    if len(laws) != n*(n-1)//2:
        raise ValueError("Missing pairwise histograms")

    error = F(data.get("depth_error", 0))
    if error < 0 or (error and not data.get("empirical", False)):
        raise ValueError("depth_error must be nonnegative and used in empirical mode")
    if error:
        depths = sorted({b for mu in laws.values() for b in mu})
        groups = []
        for b in depths:
            if not groups or b - groups[-1][-1] > 2*error:
                groups.append([])
            groups[-1].append(b)
        if any(group[-1]-group[0] > 2*error for group in groups):
            raise ValueError("Observed depths violate the separated-error model")
        snapped = {b: (group[0]+group[-1])/2 for group in groups for b in group}
        for key, mu in laws.items():
            grouped = defaultdict(F)
            for b, p in mu.items():
                grouped[snapped[b]] += p
            if max(grouped) >= min(tips[i] for i in key):
                raise ValueError("Inferred event is outside the terminal segments")
            laws[key] = dict(grouped)

    minima = {key: min(mu) for key, mu in laws.items()}
    remaining = list(range(n))
    peeled = []
    while len(remaining) > 2:
        r = min(minima[i,j] for i,j in combinations(remaining, 2))
        outside = [i for i in remaining if all(
            i == j or minima[pair(i,j)] == r for j in remaining)]
        if len(outside) != 1:
            raise ValueError("Pair minima do not resolve a serial outgroup")
        peeled.append(outside[0])
        remaining.remove(outside[0])
    order = remaining + peeled[::-1]
    last = {i: None for i in order}
    stages = []
    for z, label in enumerate(order[1:], 1):
        r = minima[pair(order[0], label)]
        if any(minima[pair(i,label)] != r for i in order[:z]):
            raise ValueError("Inconsistent outgroup depth")
        events = []
        for j, old in enumerate(order[:z]):
            threshold = r if last[old] is None else last[old]
            for a, w in laws[pair(old,label)].items():
                if a > threshold:
                    events.append((a, j, w))
        if len({a for a, _, _ in events}) != len(events):
            raise ValueError("Two incoming contacts have the same depth")
        rem = F(1)
        pulses = []
        for a, j, w in sorted(events, reverse=True):
            if w >= rem:
                raise ValueError("The estimated resident mass must be positive")
            pulses.append({"donor": j, "depth": a, "gamma": w/rem})
            rem -= w
        for i in order[:z+1]:
            last[i] = max(r, last[i]) if last[i] is not None else r
        for a, j, _ in events:
            last[order[j]] = max(last[order[j]], a)
            last[label] = max(last[label], a)
        stages.append({"root": r, "pulses": pulses})
    net = {"order": order, "tips": [tips[i] for i in order], "stages": stages}
    if not data.get("empirical", False):
        for spec in predict(net)["pairs"]:
            i,j = spec["i"],spec["j"]
            actual = {(tips[i]+tips[j]-d)/2: p for d,p in spec["atoms"]}
            if actual != laws[i,j]:
                raise ValueError("Input marginal laws do not fit a serial HGT network")
    return net


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("predict", "decode"))
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text(), parse_float=F)
    result = predict(data) if args.mode == "predict" else decode(data)
    print(json.dumps(result, default=str, indent=2))
