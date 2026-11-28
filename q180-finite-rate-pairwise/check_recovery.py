"""Reproduce population recovery and a seeded finite-alignment experiment."""
import argparse
import itertools
import numpy as np
from scipy.linalg import expm

from infer import estimate, pair_tables, rate_law, select_gamma


def fixture(n, equal_input):
    if n == 4:
        edges = [(4, 0, .11), (4, 1, .46), (4, 5, .24), (5, 2, .28), (5, 3, .65)]
    elif n == 6:
        edges = [(6, 7, .17), (6, 8, .29), (6, 9, .46), (7, 0, .09), (7, 1, .48),
                 (8, 2, .28), (8, 3, .75), (9, 4, .14), (9, 5, .60)]
    else:
        raise ValueError("the fixtures have four or six taxa")
    pi = np.array([.13, .22, .29, .36])
    ex = np.ones((4, 4)) if equal_input else np.array(
        [[0, 1.4, 3.6, .75], [1.4, 0, .54, 2.3], [3.6, .54, 0, 1.1], [.75, 2.3, 1.1, 0]])
    Q = ex * pi[None, :]
    np.fill_diagonal(Q, 0.)
    np.fill_diagonal(Q, -Q.sum(1))
    Q /= -pi @ np.diag(Q)
    adj = {}
    for a, b, t in edges:
        adj.setdefault(a, []).append((b, t))
        adj.setdefault(b, []).append((a, t))
    def walk(z, parent, d):
        yield z, d
        for c, t in adj[z]:
            if c != parent:
                yield from walk(c, z, d+t)
    paths = [dict(walk(i, -1, 0.)) for i in range(n)]
    distances = np.array([paths[i][j] for i, j in itertools.combinations(range(n), 2)])
    return edges, pi, Q, distances


def run(n, equal_input, family, sites=0, estimate_invariant=True, seed=60217, compare=False):
    edges, pi, Q, dist = fixture(n, equal_input)
    labels = [chr(65+i) for i in range(n)]
    k = 4 if family == "gamma" else 2
    params = [np.log(.8)] if family == "gamma" else [-.65, .9]
    if estimate_invariant:
        params.append(.18)
    w, r = rate_law(params, k, family, estimate_invariant)
    tables = [np.diag(pi) @ sum(a*expm(b*t*Q) for a, b in zip(w, r)) for t in dist]
    composition = pi
    if sites:
        rng = np.random.default_rng(seed)
        rate_index = rng.choice(len(w), size=sites, p=w)
        node = {n: rng.choice(4, size=sites, p=pi)}
        for u, v, length in edges:
            child = np.empty(sites, dtype=int)
            for i, speed in enumerate(r):
                keep = np.flatnonzero(rate_index == i)
                probs = expm(speed*length*Q)[node[u][keep]]
                child[keep] = np.minimum(3, (rng.random(len(keep))[:, None]
                                             > probs.cumsum(axis=1)).sum(axis=1))
            node[v] = child
        composition, tables = pair_tables(np.array([node[i] for i in range(n)]), 4)
    ans = estimate(labels, composition, np.array(tables), k=k, family=family, trials=24,
                   invariant=estimate_invariant)
    err = np.max(np.abs(np.array(ans["pair_distances"]) - dist))
    print(f'{family} n={n} equal_input={equal_input} sites={sites or "population"} '
          f'seed={seed if sites else None} shape={ans["shape"]} p={ans["p_invariant"]:.6g} '
          f'max_distance_error={err:.5g} residual={ans["calibration_residual"]:.5g}')
    print(ans["newick"])
    if compare:
        best = select_gamma(labels, composition, np.array(tables), sites,
                            trials=32+int(np.ceil(sites**.25)))
        print("Order selection:", best["family"], best["positive_classes"],
              "positive categories;", "generating categories:", k)
    if not sites:
        np.testing.assert_allclose(ans["rates"], r, atol=2e-5)
        np.testing.assert_allclose(ans["weights"], w, atol=2e-5)
        np.testing.assert_allclose(ans["Q"], Q, atol=2e-5)
        assert err < 2e-5 and ans["tree_distance_residual"] < 2e-5


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--sites", type=int, default=0, help="also simulate this many sites")
    cli.add_argument("--replicates", type=int, default=1, help="consecutive seeds starting at 60217")
    cli.add_argument("--select-first", action="store_true", help="also compare orders on the first simulated alignment")
    args = cli.parse_args()
    sample = args.sites
    run(4, False, "gamma")
    run(6, True, "gamma")
    run(6, False, "free")
    run(6, True, "gamma", estimate_invariant=False)
    if sample:
        for rep in range(args.replicates):
            run(6, False, "gamma", sites=sample, seed=60217 + rep, compare=args.select_first and rep == 0)
