"""Population recovery of a finite rate law from the paper's moment tables.

This floating-point implementation raises an error for visibly degenerate
pencils and does not quantify finite-sample error.
"""

import argparse
import json
from pathlib import Path

import numpy as np


def pencil(first, second, tolerance=1e-9):
    """Read the real eigenvalues and leading-block weights from a pencil."""
    first, second = np.asarray(first, dtype=float), np.asarray(second, dtype=float)
    if first.ndim != 2 or first.shape[0] != first.shape[1] or second.shape != first.shape:
        raise ValueError("two square matrices of the same size are required")
    singular = np.linalg.svd(first, compute_uv=False)
    count = int(np.count_nonzero(singular > tolerance * singular[0]))
    if not count:
        raise ValueError("the population moment matrix must have positive rank")
    u, v = first[:count, :count], second[:count, :count]
    values, vectors = np.linalg.eig(np.linalg.solve(u.T, v.T).T)
    if max(np.max(abs(values.imag)), np.max(abs(vectors.imag))) > tolerance:
        raise ValueError("the fitted pencil does not give real eigenvalues and eigenvectors")
    order = np.argsort(values.real)
    nodes, basis = values.real[order], vectors.real[:, order]
    if np.any(abs(basis[0]) <= tolerance) or np.any(np.diff(nodes) <= tolerance):
        raise ValueError("the fitted pencil does not give resolved normalized directions")
    basis = basis / basis[0]
    return nodes, np.linalg.solve(basis, u[:, 0])


def decode(nodes, weights, tolerance=1e-9):
    """Undo the exponential transform with positive-rate conditional mean one."""
    if np.any(nodes <= 0) or np.any(nodes > 1 + tolerance) or np.any(weights <= 0):
        raise ValueError("the pencil is outside the allowed finite mixing model")
    active = nodes < 1 - tolerance
    if not np.any(active):
        raise ValueError("at least one resolved positive rate is required")
    logs = -np.log(nodes[active])
    scale = float(np.average(logs, weights=weights[active]))
    rates = np.zeros_like(nodes)
    rates[active] = logs / scale
    return {
        "nodes": nodes.tolist(),
        "weights": weights.tolist(),
        "rates": rates.tolist(),
        "invariant_fraction": float(np.sum(weights[~active])),
        "reference_scale": scale,
    }


def arbitrary_star(first, second, tolerance=1e-9):
    return decode(*pencil(first, second, tolerance), tolerance)


def uniform_star(moments, tolerance=1e-9):
    """Difference the moment sequence to remove the possible atom at one."""
    moments = np.asarray(moments, dtype=float)
    if moments.ndim != 1 or len(moments) < 3 or len(moments) % 2 != 1:
        raise ValueError("need moments of orders 0 through 2K")
    cap = (len(moments) - 1) // 2
    shifted = moments[:-1] - moments[1:]
    index = np.arange(cap)
    orders = index[:, np.newaxis] + index
    nodes, tilted = pencil(shifted[orders], shifted[orders + 1], tolerance)
    weights = tilted / (1 - nodes)
    invariant = float(moments[0] - weights.sum())
    if invariant < -tolerance:
        raise ValueError("the recovered invariant mass is negative")
    if invariant > tolerance:
        nodes = np.append(nodes, 1)
        weights = np.append(weights, invariant)
    return decode(nodes, weights, tolerance)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("moments", type=Path)
    parser.add_argument("--tolerance", type=float, default=1e-9)
    args = parser.parse_args()
    data = json.loads(args.moments.read_text())
    if "moments" in data:
        result = uniform_star(data["moments"], args.tolerance)
    else:
        result = arbitrary_star(data["first"], data["second"], args.tolerance)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
