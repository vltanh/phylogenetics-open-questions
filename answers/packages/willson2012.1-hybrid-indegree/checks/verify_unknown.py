#!/usr/bin/env python3
"""Independent exact checks for the unknown-inheritance reconstruction."""
from fractions import Fraction as Q
from pathlib import Path
import importlib.util
import json
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))
import infer_lengths as lengths
import infer_parameters as parameters

spec = importlib.util.spec_from_file_location("original_checks", root / "checks/verify.py")
original_checks = importlib.util.module_from_spec(spec)
spec.loader.exec_module(original_checks)


def fork_network(degrees, omit_one_fork=False):
    parents, probability, weights, observed = [[]], [[]], [Q(0)], [0]
    hybrids, forks = [], []

    def normal(parent):
        v = len(parents)
        parents.append([parent]); probability.append([Q(1)])
        weights.append(Q(v + 3, 11))
        return v

    for k in degrees:
        pp = []
        for i in range(k):
            anchor = hybrids[-1] if hybrids and i % 2 == 0 else 0
            if omit_one_fork and i == k - 1:
                pp.append(normal(anchor))
            else:
                s = normal(anchor); forks.append(s)
                p = normal(s); z = normal(s)
                pp.append(p); observed.append(z)
        h = len(parents)
        parents.append(pp)
        probability.append([Q(i + 1, k * (k + 1) // 2) for i in range(k)])
        weights.append(Q(0)); hybrids.append(h)
        observed.extend(normal(p) for p in pp)
        observed.append(normal(h))
    return parents, probability, observed, weights, forks


def check(data):
    parents, alpha, observed, weights, forks = data
    lengths.validate(parents, alpha, observed)
    kernel = lengths.covariance(parents, alpha, weights)
    assert kernel == original_checks.enumeration(parents, alpha, weights)
    distances = lengths.distances_from_covariance(kernel, observed)
    inferred, recovered, residual, certificates = parameters.recover(parents, observed, distances)
    assert inferred == alpha and recovered == weights and residual == 0
    assert all(Q(c["matrix_determinant"]) != 0 for c in certificates)
    return distances, certificates


def check_interval():
    parents = [[], [0], [1], [0], [0], [1], [2], [3], [4], [2, 3, 4], [9]]
    observed = [0, 5, 6, 7, 8, 10]
    heights = [0, 2, 3, 2, 2, Q(5, 2)]
    crossed = {(5, 6): 1, (5, 10): Q(1, 2), (6, 10): 1,
               (7, 10): Q(1, 4), (8, 10): Q(1, 4)}
    expected = [[0 if i == j else heights[i] + heights[j] -
                 2 * crossed.get(tuple(sorted((u, v))), 0)
                 for j, v in enumerate(observed)] for i, u in enumerate(observed)]
    for num in range(8, 25):
        t = Q(num, 64)
        q = Q(1, 2) - t
        b, c = Q(1, 4) / t, Q(1, 4) / q
        w = [0, 1, 1, b, c, 1, 1, 2 - b, 2 - c, 0, 1]
        assert min(w[1:9]) >= 0
        assert (min(w[1:9]) == 0) == (num in (8, 24))
        alpha = [[Q(1)] * len(p) for p in parents]
        alpha[9] = [Q(1, 2), t, q]
        direct = original_checks.enumeration(parents, alpha, w)
        assert lengths.distances_from_covariance(direct, observed) == expected
        recovered = parameters.recover(parents, observed, expected, {9: alpha[9]})
        assert recovered == (alpha, w, 0, [])
    try:
        parameters.recover(parents, observed, expected)
    except parameters.CertificateUnavailable:
        pass
    else:
        raise AssertionError("The interval of solutions precludes a rank certificate")


def main():
    check_interval()
    for k in range(2, 31):
        check(fork_network([k]))
        check(fork_network([k], omit_one_fork=True))
    interacting = fork_network([3, 4, 2])
    distances, certificates = check(interacting)
    parents, alpha, observed, weights, _ = interacting
    data = {"parents": parents, "observed": observed,
            "distances": [list(map(str, row)) for row in distances]}
    assert json.loads((root / "checks/unknown-example.json").read_text()) == data
    for v in (v for v, pp in enumerate(parents) if len(pp) > 1):
        inferred, w, residue, certs = parameters.recover(
            parents, observed, distances, {v: alpha[v]})
        assert inferred == alpha and w == weights and residue == 0
        assert {c["hybrid"] for c in certs} == {u for u, pp in enumerate(parents)
                                                if u != v and len(pp) > 1}
    # The star has no informative external observation.
    p, a, obs, w = original_checks.star(3)
    d = lengths.distances_from_covariance(lengths.covariance(p, a, w), obs)
    try:
        parameters.recover(p, obs, d)
    except parameters.CertificateUnavailable:
        pass
    else:
        raise AssertionError("The nonidentifiable star must not receive a full-rank certificate")
    print("Verified the interval, fork recovery, mixed inheritance and rank failure.")


if __name__ == "__main__":
    main()
