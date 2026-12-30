"""Independent exact audit by building the DAG and enumerating its displayed trees."""
from collections import defaultdict
from copy import deepcopy
from fractions import Fraction as F
from itertools import product
import json
from math import exp
from pathlib import Path

from inference import fit, forward, realize
from histograms import decode, predict
from sequences import from_alignments


def enumerate_distances(net):
    tips = net["tips"]
    n = len(tips)
    parent = {}
    depth = {}
    segments = [[] for _ in tips]
    switches = []
    for i, u in enumerate(tips):
        depth[("leaf", i)] = u
    for z, stage in enumerate(net["stages"], 1):
        root = ("root", z)
        depth[root] = stage["root"]
        if z > 1:
            parent[("root", z-1)] = root
        for k, pulse in enumerate(stage["pulses"]):
            i, a, g = pulse["donor"], pulse["depth"], pulse["gamma"]
            tail, head = ("donor", z, k), ("hybrid", z, k)
            depth[tail] = depth[head] = a
            segments[i].append(tail)
            segments[z].append(head)
            switches.append((tail, head, g))
    for i, nodes in enumerate(segments):
        previous = ("root", max(1, i))
        for vertex in sorted(nodes, key=depth.__getitem__) + [("leaf", i)]:
            assert depth[previous] < depth[vertex]
            parent[vertex] = previous
            previous = vertex
    mean = [[F(0)] * n for _ in tips]
    hist = {(i,j): defaultdict(F) for j in range(n) for i in range(j)}
    total = F(0)
    for bits in product((False, True), repeat=len(switches)):
        p = parent.copy()
        prob = F(1)
        for use, (tail, head, g) in zip(bits, switches):
            if use:
                p[head] = tail
            prob *= g if use else 1-g
        ancestors = []
        for i in range(n):
            cur = ("leaf", i)
            path = {cur}
            while cur in p:
                cur = p[cur]
                assert cur not in path
                path.add(cur)
            ancestors.append(path)
        for i in range(n):
            for j in range(i):
                ancestor_depth = max(depth[v] for v in ancestors[i] & ancestors[j])
                distance = tips[i]+tips[j]-2*ancestor_depth
                mean[i][j] += prob * distance
                if prob:
                    hist[j,i][distance] += prob
        total += prob
    assert total == 1
    labels = net.get("order", list(range(n)))
    index = {label: i for i, label in enumerate(labels)}
    histogram = predict(net)
    for pair_spec in histogram["pairs"]:
        i,j = sorted((index[pair_spec["i"]], index[pair_spec["j"]]))
        assert dict(pair_spec["atoms"]) == hist[i,j]
    rebuilt = predict(decode(histogram))
    def laws(data):
        return {(p["i"],p["j"]): dict(p["atoms"]) for p in data["pairs"]}
    assert laws(histogram) == laws(rebuilt)
    if len(set(tips)) == 1:
        uncalibrated = {"n": n, "pairs": histogram["pairs"]}
        assert laws(predict(decode(uncalibrated))) == laws(histogram)
    return [[mean[max(i, j)][min(i, j)] for j in range(n)] for i in range(n)]


def audit(d):
    net = realize(d)
    order = net["order"]
    target = [[d[i][j] for j in order] for i in order]
    assert forward(net) == target == enumerate_distances(net)
    return net


def split_one(net):
    """Split an internal pulse on the final recipient, preserving effective mass."""
    net = deepcopy(net)
    stage = net["stages"][-1]
    old = stage["pulses"]
    # Pairs (0,n-1) are nonadjacent on a caterpillar with n >= 4.
    chosen = next(p for p in old if p["donor"] == 0)
    a = chosen["depth"]
    landmarks = [net["tips"][0], net["tips"][-1], stage["root"]]
    for earlier in net["stages"][:-1]:
        landmarks.extend(p["depth"] for p in earlier["pulses"] if p["donor"] == 0)
    landmarks.extend(p["depth"] for p in old if p is not chosen)
    eps = min(abs(a-u) for u in landmarks if u != a)/3
    rem = F(1)
    events = []
    for pulse in old:
        i, x, g = pulse["donor"], pulse["depth"], pulse["gamma"]
        w = rem*g
        rem -= w
        if pulse is chosen:
            events.extend(((x-eps, i, w/2), (x+eps, i, w/2)))
        else:
            events.append((x, i, w))
    rem = F(1)
    stage["pulses"] = []
    for x, i, w in sorted(events, reverse=True):
        stage["pulses"].append({"donor": i, "depth": x, "gamma": w/rem})
        rem -= w
    return net


def audit_sequence_decoder():
    """Four alignments with rounded JC69 pair frequencies for known switchings."""
    loci = []
    length = 400000
    for old_depth, direct in product((0.16, 0.09), (False, True)):
        ages = [old_depth, 0.04 if direct else 0.34, old_depth if direct else 0.34]
        q01, q02, q12 = [0.75 * (1-exp(-8*t/3)) for t in ages]
        # One private mismatch block per taxon realizes the three pair frequencies.
        blocks = [round(length*x/2) for x in
                  (q01+q02-q12, q01+q12-q02, q02+q12-q01)]
        assert min(blocks) >= 0 and sum(blocks) <= length
        alignment = ["".join(("C" if i == j else "A")*size
                             for j, size in enumerate(blocks)) + "A"*(length-sum(blocks))
                     for i in range(3)]
        loci.append(alignment)
    result = from_alignments({"loci": loci})
    net = result["network"]
    assert net["order"] == [0, 1, 2]
    e = result["simultaneous_depth_error"]
    for stage, root, contact in zip(net["stages"], (0.16, 0.34), (0.09, 0.04)):
        assert abs(stage["root"] + root) <= e
        pulse, = stage["pulses"]
        assert pulse["donor"] == 0 and pulse["gamma"] == F(1, 2)
        assert abs(pulse["depth"] + contact) <= e


if __name__ == "__main__":
    d = json.loads(Path(__file__).with_name("quartet.json").read_text())["distances"]
    quartet = audit(d)
    for _ in range(3):
        quartet = split_one(quartet)
        assert enumerate_distances(quartet) == d
    nonclock = [[0 if i == j else x + [3, 1, 8, 5][i] + [3, 1, 8, 5][j]
                 for j, x in enumerate(row)] for i, row in enumerate(d)]
    audit(nonclock)
    audit([[0 if i == j else 10 if 4 in (i,j) else d[i][j]
            for j in range(5)] for i in range(5)])
    star = [[0 if i == j else 6 for j in range(4)] for i in range(4)]
    audit(star)
    # A non-tree metric in the same calibrated open model.
    perturbed = deepcopy(d)
    perturbed[0][1] = perturbed[1][0] = F(8001,1000)
    base = realize(d)
    cal = [{"root": s["root"], "depths": [p["depth"] for p in sorted(
        s["pulses"], key=lambda p:p["donor"])]} for s in base["stages"]]
    model = {"tips": base["tips"], "stages": fit(perturbed, base["tips"], cal)}
    assert enumerate_distances(model) == perturbed
    # Absent contacts and a relabeling that changes which basal role is selected.
    sparse = deepcopy(base)
    sparse["order"] = [3, 0, 2, 1]
    sparse["stages"][-1]["pulses"] = []
    enumerate_distances(sparse)
    observed = forward(sparse)
    recovered = fit(observed, sparse["tips"], cal, allow_absent=True)
    assert all(p["gamma"] == 0 for p in recovered[-1]["pulses"])
    # Each atom produces two perturbed measurements at opposite error limits.
    exact = predict(quartet)
    noisy = deepcopy(exact)
    error = F(1, 10**5)
    for spec in noisy["pairs"]:
        spec["atoms"] = [(d + sign*2*error, p/2) for d, p in spec["atoms"]
                         for sign in (-1, 1)]
    noisy.update(empirical=True, depth_error=error)
    assert decode(noisy) == decode(exact)
    audit_sequence_decoder()
    print("Exact displayed-tree and pairwise-distribution checks passed for clock, nonclock, star, five tips,"
          " three pulse refinements, a non-tree perturbation, missing contacts, and bounded measurement error.")
