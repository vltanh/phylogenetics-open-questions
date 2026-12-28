"""Run the posterior benchmarks or reconstruct their summaries from trprobs files."""

import json
import re
import sys
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from random import Random
from statistics import mean

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from spr import add_leaf, descend, distances, edges, link, score

ROOT = Path(__file__).parent
SOURCE = "https://raw.githubusercontent.com/zcrabbit/vbpi-nf/ba68c5d3beba22c94aa79f68ee0631f6d222432b/data/raw_data_DS1-11/{}/rep_1/{}.trprobs"
DIGESTS = {
    "DS1": "ca5dde064f6293e2ee6780e694dccbf7a42031748977f84f9a2c755529c795dc",
    "DS2": "4c82924ff48729beccb79f11365ad38e871af6362169600ece82192d955801d2",
    "DS3": "caa311092aea98f35dc2ae57c28d455ec6cca3026a45de1c1ea6709e13d1fa47",
    "DS4": "8aac12432c7f0c479b4ce22f0d912f79b4bba0cd4f3eb12efcf3e0038512bff5",
}


def parse(s, n):
    stack = []
    graph = {}
    next_id = n
    assert re.fullmatch("[(),0-9]+", s)
    for token in re.findall(r"[()]|[0-9]+", s):
        if token == "(":
            stack.append(None)
        elif token == ")":
            while stack[-1] is not None:
                link(graph, next_id, stack.pop())
            stack.pop()
            stack.append(next_id)
            next_id += 1
        else:
            stack.append(int(token) - 1)
    assert len(stack) == 1 and set(graph) == set(range(2 * n - 2))
    assert all(len(graph[v]) == (1 if v < n else 3) for v in graph)
    return graph


def summarise(path, dataset):
    raw = (path / (dataset + ".trprobs")).read_bytes()
    assert sha256(raw).hexdigest() == DIGESTS[dataset], SOURCE.format(dataset, dataset)
    lines = [
        line for line in raw.decode().splitlines() if line.lstrip().startswith("tree ")
    ]
    n = 1 + lines[0].split("]")[-1].count(",")
    indices = list(combinations(range(n), 2))
    a = dict.fromkeys(indices, 0)
    c = w = peak = 0
    modes = []
    for line in lines:
        digits, s = re.search(r"\[&W 0\.([0-9]{6})\] (.+);", line).groups()
        v = int(digits)
        t = parse(s, n)
        for ij, d in distances(t, n).items():
            a[ij] += v * d
            c += v * d * d
        w += v
        if len(modes) < 11:
            modes.append(sorted(edges(t)))
        if peak < v:
            peak, mode = v, sorted(edges(t))
    assert modes[0] == mode
    return {
        "other_modes": modes[1:],
        "n": n,
        "weight": w,
        "constant": c,
        "mean_sums": list(a.values()),
        "mode": mode,
    }


def starts(n, mode, other_modes, trials):
    graph = {}
    for u, v in mode:
        link(graph, u, v)
    yield "MAP", graph
    for rank, row in enumerate(other_modes, 2):
        graph = {}
        for u, v in row:
            link(graph, u, v)
        yield "rank" + str(rank), graph
    for seed in range(trials):
        rng = Random(seed)
        graph = {}
        for i in range(3):
            link(graph, i, n)
        for k in range(3, n):
            graph = add_leaf(graph, k, n + k - 2, rng.choice(sorted(edges(graph))))
        yield str(seed), graph


def run(samples, trials=10):
    for dataset, entry in samples.items():
        n, w, c = (entry[k] for k in ("n", "weight", "constant"))
        a = dict(zip(combinations(range(n), 2), entry["mean_sums"], strict=True))
        random_rows = []
        ranked = []
        for label, initial in starts(n, entry["mode"], entry["other_modes"], trials):
            t = initial
            results = []
            for method in ("NNI", "SPR", "TBR"):
                t, v, h = descend(t, n, w, a, method)
                assert v == score(t, n, w, a)
                results.extend([len(h), v + c])
            assert results[5] <= results[3] <= results[1]
            for method in ("SPR", "TBR"):
                t, v, h = descend(initial, n, w, a, method)
                assert v == score(t, n, w, a)
                results.extend([len(h), v + c])
            print(dataset, n, w, label, *results, flush=True)
            if label == "MAP":
                map_loss = results[1]
                assert all(value == 0 for value in results[::2])
            elif label.startswith("rank"):
                ranked.append(results)
            else:
                random_rows.append(results)
                assert results[4] == 0
                assert results[1] > max(results[3], results[7], results[9])
                assert map_loss <= min(results[3], results[7], results[9])
        print(dataset, "MAP", round(map_loss / w, 1))
        for group, subset in [("uniform", random_rows), ("ranked", ranked)]:
            for j, method in [
                (0, "NNI"),
                (6, "SPR"),
                (8, "TBR"),
                (2, "NNI then SPR"),
                (4, "staged"),
            ]:
                steps = mean(
                    sum(row[: j + 1 : 2]) if j <= 4 else row[j] for row in subset
                )
                loss = mean(row[j + 1] for row in subset) / w
                print(
                    dataset,
                    group,
                    method,
                    "moves",
                    round(steps, 1),
                    "loss",
                    round(loss, 1),
                )


if __name__ == "__main__":
    if len(sys.argv) == 2:
        print(json.dumps({k: summarise(Path(sys.argv[1]), k) for k in DIGESTS}))
    else:
        run(json.loads((ROOT / "posterior.json").read_text()))
