"""Independent profile-distance oracle for the three-point Gaussian test."""
import json
import numpy as np


def gap_distance(d, covariance):
    j = int(np.argmax(d))
    gaps = []
    for k in range(3):
        if k != j:
            variance = covariance[j, j] + covariance[k, k] - 2 * covariance[j, k]
            gaps.append((d[j] - d[k]) / np.sqrt(variance))
    return max(0.0, min(gaps))


def profile_distance(d, covariance):
    precision = np.linalg.inv(covariance)
    candidates = []
    for i in range(3):
        basis = np.column_stack((np.ones(3), -np.eye(3)[:, i]))
        beta = np.linalg.solve(basis.T @ precision @ basis, basis.T @ precision @ d)
        if beta[1] < 0:
            beta = np.array([(np.ones(3) @ precision @ d) /
                             (np.ones(3) @ precision @ np.ones(3)), 0])
        residual = d - basis @ beta
        candidates.append(float(residual @ precision @ residual))
    return np.sqrt(max(0.0, min(candidates)))


def main():
    rng = np.random.default_rng(20261129)
    max_error = 0.0
    count = 0
    for _ in range(250):
        a = rng.normal(size=(3, 3))
        covariance = a @ a.T + 0.1 * np.eye(3)
        for _ in range(8):
            d = rng.normal(size=3) * 3
            exact = gap_distance(d, covariance)
            oracle = profile_distance(d, covariance)
            error = abs(exact - oracle)
            assert error < 2e-10, (d, covariance, exact, oracle)
            max_error = max(max_error, error)
            shift = rng.normal()
            assert abs(gap_distance(d + shift, covariance) - exact) < 1e-12
            perm = rng.permutation(3)
            assert abs(gap_distance(d[perm], covariance[np.ix_(perm, perm)]) - exact) < 1e-12
            count += 1
    print(json.dumps({"profile_comparisons": count, "translation_checks": count,
                      "permutation_checks": count, "max_absolute_error": max_error,
                      "role": "Independent floating-point corroboration; not a proof"}, indent=2))


if __name__ == "__main__":
    main()
