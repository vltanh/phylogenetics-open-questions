"""Check moving secants against exact product Jacobians for mixed forest boundaries."""
from itertools import combinations
import numpy as np


def pair_paths(edges, taxa):
    adjacency = {}
    for column, (u, v) in enumerate(edges):
        adjacency.setdefault(u, []).append((v, column))
        adjacency.setdefault(v, []).append((u, column))
    rows = []
    for a, b in combinations(taxa, 2):
        stack = [(a, None, [])]
        while stack:
            here, parent, path = stack.pop()
            if here == b:
                row = np.zeros(len(edges), dtype=bool)
                row[path] = True
                rows.append(row)
                break
            stack.extend((v, here, path + [i]) for v, i in adjacency[here] if v != parent)
    return np.array(rows)


def covariance(paths, q):
    return np.prod(np.where(paths, q, 1), axis=1)


def jacobian(paths, q):
    answers = []
    for edge in range(len(q)):
        lifted = q.copy()
        lifted[edge] = 1
        answers.append(paths[:, edge] * covariance(paths, lifted))
    return np.array(answers).T


def main():
    edges = [(0, 6), (1, 6), (6, 7), (2, 7), (7, 8), (3, 8), (8, 9), (4, 9), (5, 9)]
    paths = pair_paths(edges, range(6))
    rng = np.random.default_rng(281)
    radii = [0.03, 0.003, 0.0003, 0.00003]
    errors = np.zeros(len(radii))
    for _ in range(80):
        perm = rng.permutation(len(edges))
        cuts = perm[:2]
        contractions = perm[2:4]
        stable = perm[4:]
        base = rng.uniform(0.35, 0.7, len(edges))
        base[cuts] = 0
        base[contractions] = 1
        upper_velocity = rng.uniform(-0.3, 0.3, len(stable))
        lower_velocity = rng.uniform(-0.3, 0.3, len(stable))
        for i, r in enumerate(radii):
            q, lower = base.copy(), base.copy()
            q[cuts] = [r, r**1.5]
            q[contractions] = [1-r, 1-r**2]
            q[stable] += r*upper_velocity
            lower[stable] += r*lower_velocity
            x, y = covariance(paths, q), covariance(paths, lower)
            secant = (x-y)/np.linalg.norm(x-y)
            J = jacobian(paths, q)
            assert np.allclose(J * q[np.newaxis, :], x[:, np.newaxis] * paths)
            coeff = np.linalg.lstsq(J, secant, rcond=1e-14)[0]
            residual = np.linalg.norm(secant-J@coeff)
            errors[i] = max(errors[i], residual)
    print("80 mixed six-taxon boundaries with moving lower points and four distinct degeneration rates")
    for r, error in zip(radii, errors):
        print(f"r={r:.5g}  largest distance of unit secant from the tangent space {error:.7g}")
    assert errors[-1] < 0.001 and errors[-1] < errors[0] / 100


if __name__ == "__main__":
    main()
