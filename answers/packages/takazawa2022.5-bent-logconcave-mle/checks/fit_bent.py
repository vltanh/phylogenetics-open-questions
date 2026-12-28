#!/usr/bin/env python3
"""Finite-union fitting for bent log-concave densities on a finite star.

Exact mathematical reduction; floating-point convex subproblem solver.
Inputs are positive-radius observations (ray, radius, weight). Distinct rays
meet at radius zero. For at least two occupied rays all fitted supports end at
the outermost sample. One occupied ray uses its ordinary interval hull.

No numerical output is advertised as an exact transcendental optimum or a
kernel-verified certificate. See docs/paper.pdf and FORMAL_SCOPE.md.
"""
from __future__ import annotations
import argparse
import json
import math
from collections import defaultdict
from pathlib import Path
import numpy as np
from scipy.optimize import LinearConstraint, minimize


def exp_integral_moments(z: float) -> tuple[float, float]:
    """J(z)=integral_0^1 exp(z*t)dt and J'(z), with stable small-z series."""
    if abs(z) < 1e-3:
        j = 0.0
        jp = 0.0
        fact = 1.0
        power = 1.0
        for k in range(14):
            if k:
                fact *= k
                power *= z
            j += power / (fact * (k + 1))
            jp += power / (fact * (k + 2))
        return j, jp
    ez = math.exp(z)
    return math.expm1(z) / z, ((z - 1.0) * ez + 1.0) / (z * z)


def segment_mass_gradient(length: float, left: float, right: float):
    j, jp = exp_integral_moments(right - left)
    scale = length * math.exp(left)
    return scale * j, scale * (j - jp), scale * jp


def fit(observations, kappa: float = 2.0, tolerance: float = 1e-10):
    if not math.isfinite(kappa) or kappa < 1:
        raise ValueError('kappa must be finite and at least one')
    groups = defaultdict(lambda: defaultdict(float))
    for ray, radius, weight in observations:
        radius, weight = float(radius), float(weight)
        if not (math.isfinite(radius) and radius > 0 and math.isfinite(weight) and weight > 0):
            raise ValueError('observations require finite positive radii and weights')
        groups[str(ray)][radius] += weight
    if not groups:
        raise ValueError('at least two distinct sample locations are needed')
    rays = sorted(groups)
    if len(rays) == 1 and len(groups[rays[0]]) < 2:
        raise ValueError('the one-point sample has no density MLE')
    use_origin = len(rays) > 1
    knots = {}
    index = {}
    columns = [('origin', 0.0)] if use_origin else []
    sample_weights = [0.0] if use_origin else []
    total_weight = sum(sum(g.values()) for g in groups.values())
    for ray in rays:
        knots[ray] = sorted(groups[ray])
        for x in knots[ray]:
            index[(ray, x)] = len(columns)
            columns.append((ray, x))
            sample_weights.append(groups[ray][x] / total_weight)
    nvar = len(columns)
    sample_weights = np.asarray(sample_weights)
    segments = []
    slope_rows = {}
    base_rows = []
    for ray in rays:
        xs = ([0.0] if use_origin else []) + knots[ray]
        ids = ([0] if use_origin else []) + [index[(ray, x)] for x in knots[ray]]
        slopes = []
        for a, b, ia, ib in zip(xs[:-1], xs[1:], ids[:-1], ids[1:]):
            length = b - a
            row = np.zeros(nvar)
            row[ia], row[ib] = -1 / length, 1 / length
            slopes.append(row)
            segments.append((length, ia, ib))
        slope_rows[ray] = slopes
        base_rows.extend(slopes[j] - slopes[j + 1] for j in range(len(slopes) - 1))
    support_length = sum(s[0] for s in segments)
    initial = np.full(nvar, -math.log(support_length))

    def mass_gradient(theta):
        total = 0.0
        gradient = np.zeros(nvar)
        for length, ia, ib in segments:
            part, ga, gb = segment_mass_gradient(length, float(theta[ia]), float(theta[ib]))
            total += part
            gradient[ia] += ga
            gradient[ib] += gb
        return total, gradient

    def objective(theta):
        mass, gradient = mass_gradient(theta)
        return mass - float(sample_weights @ theta), gradient - sample_weights

    outputs = []
    orientations = rays if use_origin else [rays[0]]
    for chosen in orientations:
        rows = [row.copy() for row in base_rows]
        if use_origin:
            scales = {ray: (kappa if ray == chosen else 1.0) for ray in rays}
            for i, ray in enumerate(rays):
                for other in rays[i + 1:]:
                    rows.append(-slope_rows[ray][0] / scales[ray] - slope_rows[other][0] / scales[other])
        matrix = np.asarray(rows).reshape((-1, nvar))
        constraints = [] if not rows else [LinearConstraint(matrix, 0.0, np.inf)]
        result = minimize(objective, initial, jac=True, constraints=constraints,
                          method='SLSQP', options={'ftol': tolerance, 'maxiter': 5000})
        theta = np.array(result.x)
        raw_mass, _ = mass_gradient(theta)
        theta -= math.log(raw_mass)
        mass, gradient = mass_gradient(theta)
        min_slack = float(np.min(matrix @ theta)) if rows else 0.0
        loss = float(sample_weights @ theta)
        profiles = {}
        for ray in rays:
            x = ([0.0] if use_origin else []) + knots[ray]
            ids = ([0] if use_origin else []) + [index[(ray, r)] for r in knots[ray]]
            profiles[ray] = [{'radius': a, 'log_density': float(theta[b])} for a, b in zip(x, ids)]
        outputs.append({'orientation': chosen, 'optimizer_success': bool(result.success),
                        'message': str(result.message), 'iterations': int(result.nit),
                        'log_likelihood': loss, 'mass': mass, 'minimum_constraint_slack': min_slack,
                        'profiles': profiles,
                        'numerical_candidate': True})
    good = [o for o in outputs if o['optimizer_success'] and o['minimum_constraint_slack'] >= -1e-6]
    if not good:
        raise RuntimeError('no converged feasible numerical candidate; inspect subproblem outputs')
    value = max(o['log_likelihood'] for o in good)
    ties = [o['orientation'] for o in good if value - o['log_likelihood'] <= 1e-7]
    return {'kappa': kappa, 'occupied_rays': len(rays), 'dimension': 1, 'candidates': outputs,
            'all_subproblems_converged': len(good) == len(outputs),
            'global_comparison_complete': len(good) == len(outputs),
            'best_log_likelihood': value, 'best_orientations_within_1e-7': ties,
            'status': 'floating-point candidates from an exact finite-union reduction'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', nargs='?', type=Path)
    parser.add_argument('--kappa', type=float, default=2.0)
    args = parser.parse_args()
    observations = json.loads(args.input.read_text()) if args.input else [['A', 1, 1], ['B', 1, 1]]
    print(json.dumps(fit(observations, args.kappa), indent=2))

if __name__ == '__main__':
    main()
