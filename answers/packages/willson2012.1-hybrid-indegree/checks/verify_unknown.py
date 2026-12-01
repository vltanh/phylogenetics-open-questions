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


def main():
    for k in range(2, 31):
        check(fork_network([k]))
        check(fork_network([k], omit_one_fork=True))
    interacting = fork_network([3, 4, 2])
    distances, certificates = check(interacting)
    parents, alpha, observed, weights, _ = interacting
    data = {"parents": parents, "observed": observed,
            "distances": [list(map(str, row)) for row in distances]}
    (root / "checks/unknown-example.json").write_text(json.dumps(data, indent=2) + "\n")
    # The earlier positive star fiber has no informative external observation.
    p, a, obs, w = original_checks.star(3)
    d = lengths.distances_from_covariance(lengths.covariance(p, a, w), obs)
    try:
        parameters.recover(p, obs, d)
    except parameters.CertificateUnavailable:
        pass
    else:
        raise AssertionError("The nonidentifiable star must not receive a full-rank certificate")
    print("Unknown-inheritance exact verification passed: indegrees 2–30 with all forks and with one omitted fork; three interacting hybrids; deficient-rank star correctly reported.")


if __name__ == "__main__":
    main()
