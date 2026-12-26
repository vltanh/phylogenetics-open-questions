#!/usr/bin/env python3
"""Independent exact audit from 256-pattern Markov laws, with no Lean execution."""
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
from infer_quartet import PATTERNS, STATES, PAIRS, SPLITS, scores, infer


def kernel(pi, h, r, y):
    pr, py = pi[0] + pi[1], pi[2] + pi[3]
    result = []
    for i in range(4):
        row = []
        for j in range(4):
            if (i < 2) != (j < 2):
                value = (1-h) * pi[j]
            else:
                mass, other, contrast = (pr, py, r) if i < 2 else (py, pr, y)
                value = pi[j] / mass * (mass + other*h) + contrast * (int(i == j) - pi[j]/mass)
            row.append(value)
        result.append(tuple(row))
    return tuple(result)


def quartet(pi, edges, split):
    """Direct hidden-state summation, independent of the contrast formula."""
    a, b = PAIRS[split]
    c, d = [i for i in range(4) if i not in (a, b)]
    matrices = [kernel(pi, *e) for e in edges]
    law = {}
    for pattern in product(range(4), repeat=4):
        probability = F(0)
        for i, j in product(range(4), repeat=2):
            probability += (pi[i] * matrices[4][i][j] * matrices[a][i][pattern[a]]
                            * matrices[b][i][pattern[b]] * matrices[c][j][pattern[c]]
                            * matrices[d][j][pattern[d]])
        law["".join(STATES[s] for s in pattern)] = probability
    return law


def expected_signal(pi, edges, split):
    pair = PAIRS[split]
    value = (1-edges[4][0]) * (1/pi[0]+1/pi[1]) * (1/pi[2]+1/pi[3])
    for i in range(4):
        value *= edges[i][1 if i in pair else 2]
    return value


def check_kernel(pi, edge):
    k = kernel(pi, *edge)
    u, v = (1/pi[0], -1/pi[1], F(0), F(0)), (F(0), F(0), 1/pi[2], -1/pi[3])
    for i in range(4):
        assert sum(k[i]) == 1 and min(k[i]) >= 0
        assert sum(k[i][j]*u[j] for j in range(4)) == edge[1]*u[i]
        assert sum(k[i][j]*v[j] for j in range(4)) == edge[2]*v[i]
        for j in range(4):
            assert pi[i]*k[i][j] == pi[j]*k[j][i]


def main():
    pi = tuple(F(i, 10) for i in (1, 2, 3, 4))
    # Every edge below is genuine positive-rate TN93 at t=1:
    # beta=-10log(z), alpha_R=-(11-7)log(z)/(3/10),
    # alpha_Y=-(9-3)log(z)/(7/10). All are strictly positive.
    def make_edges(zs):
        return tuple((z**10, z**11, z**9) for z in zs)
    e1 = make_edges(tuple(F(i, 10) for i in (9, 8, 7, 9, 8)))
    e2 = make_edges(tuple(F(i, 10) for i in (7, 9, 8, 8, 9)))
    for e in (*e1, *e2):
        check_kernel(pi, e)
    record = {"arithmetic": "exact rational", "pi": list(map(str, pi)), "splits": {}}
    for split in range(3):
        laws = [quartet(pi, e, split) for e in (e1, e2)]
        for law, edges in zip(laws, (e1, e2)):
            assert sum(law.values()) == 1 and min(law.values()) > 0
            for leaf, state in product(range(4), range(4)):
                assert sum(p for x, p in law.items() if x[leaf] == STATES[state]) == pi[state]
            vals = scores(law, pi)
            assert vals[split] == expected_signal(pi, edges, split) > 0
            assert all(x == 0 for i, x in enumerate(vals) if i != split)
        mixture = {p: F(2, 5)*laws[0][p] + F(3, 5)*laws[1][p] for p in PATTERNS}
        vals = scores(mixture, pi)
        assert vals[split] == F(2, 5)*expected_signal(pi, e1, split) + F(3, 5)*expected_signal(pi, e2, split)
        assert all(x == 0 for i, x in enumerate(vals) if i != split)
        record["splits"][SPLITS[split]] = {"scores": list(map(str, vals)), "positive": vals[split] > 0}
        # Deterministic integer-frequency approximation exercises the actual CLI estimator.
        counts = {p: int(10**9*prob) for p, prob in mixture.items()}
        out = infer(counts)
        assert out["maximizers"] == [SPLITS[split]]
        record["splits"][SPLITS[split]]["estimated_composition_winner"] = out["maximizers"][0]
        if split == 0:
            (Path(__file__).parent / "example_counts.json").write_text(json.dumps(counts, indent=2) + "\n")
    # Strict interior resolution matters: collapsing the internal edge gives
    # the same star distribution on all topologies and zero values for all tests.
    star_edges = e1[:4] + ((F(1), F(1), F(1)),)
    stars = [quartet(pi, star_edges, split) for split in range(3)]
    assert stars[0] == stars[1] == stars[2]
    assert scores(stars[0], pi) == (0, 0, 0)
    record["collapsed_internal_edge"] = "identical laws, all scores zero"
    # Exact decisions survive valid supplied compositions outside float range.
    tiny = F(1, 10**400)
    extreme = infer({"AACC": 1}, (tiny, F(1, 4), F(1, 4), F(1, 2)-tiny))
    assert extreme["maximizers"] == ["12|34"]
    assert extreme["scores"]["12|34"] is None
    record["extreme_composition_display"] = "overflow reported as null; exact winner preserved"
    (Path(__file__).parent / "exact_certificate.json").write_text(json.dumps(record, indent=2) + "\n")
    print("PASS: ten stochastic TN93 kernels; six direct 256-pattern laws; all leaf marginals;")
    print("three mixtures with exact positive/zero tests; unknown-composition estimator;")
    print("star boundary degeneracy. Every identity above was checked over rational numbers.")


if __name__ == "__main__":
    main()
