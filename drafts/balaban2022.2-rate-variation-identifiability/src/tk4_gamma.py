#!/usr/bin/env python3
"""Population TK4+Gamma correction and unknown-shape fitting.

Inputs are population mismatch probabilities after AC, AG, AT, CG quotienting,
not raw k-mer Jaccards.  This is floating-point numerical code, not a certified
interval solver or a finite-sample confidence procedure.  Standard library only.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import math
from typing import Sequence


class ModelError(ValueError):
    """The supplied population data do not pass the requested model checks."""


@dataclass(frozen=True)
class Observation:
    omega: float
    mismatch: tuple[float, float, float, float]
    p: float
    r: float
    q1: float
    q2: float
    s1: float
    s2: float
    m11: float
    m22: float
    m12: float
    lambda0: float
    lambda1: float
    lambda2: float

    @property
    def joint(self) -> list[list[float]]:
        return [[self.s1 / 2, self.q1 / 2, self.r / 4, self.p / 4],
                [self.q1 / 2, self.s1 / 2, self.p / 4, self.r / 4],
                [self.r / 4, self.p / 4, self.s2 / 2, self.q2 / 2],
                [self.p / 4, self.r / 4, self.q2 / 2, self.s2 / 2]]


def reconstruct(omega: float, mismatch: Sequence[float], *, tol: float = 1e-10) -> Observation:
    if len(mismatch) != 4:
        raise ModelError("supply exactly four mismatch probabilities: AC AG AT CG")
    ac, ag, at, cg = map(float, mismatch)
    if not all(math.isfinite(v) for v in (omega, ac, ag, at, cg)):
        raise ModelError("all inputs must be finite")
    if not 0 < omega < 1:
        raise ModelError("composition omega must lie strictly between zero and one")
    if any(v < -tol or v > 1 + tol for v in (ac, ag, at, cg)):
        raise ModelError("mismatch probabilities must lie between zero and one")
    p = (-6 * ag + 4 * ac + 2 * at + 2 * cg) / 5
    r = (4 * ag - 6 * ac + 2 * at + 2 * cg) / 5
    q1 = (2 * ag + 2 * ac - 4 * at + cg) / 5
    q2 = (2 * ag + 2 * ac + at - 4 * cg) / 5
    v = 1 - omega
    s1, s2 = omega - q1 - (p + r) / 2, v - q2 - (p + r) / 2
    if min(p, r, q1, q2, s1, s2) < -tol:
        raise ModelError("linear reconstruction gives a negative joint probability")
    m11, m22 = (s1 - q1) / omega, (s2 - q2) / v
    m12 = (r - p) / (2 * math.sqrt(omega * v))
    gap = math.hypot(m11 - m22, 2 * m12)
    l1 = (m11 + m22 + gap) / 2
    # Determinant division avoids subtracting nearly equal trace and gap.
    l2 = (m11 * m22 - m12 * m12) / l1 if l1 > 0 else -1.0
    l0 = 1 - (p + r) / (2 * omega * v)
    if any(lam <= 0 or lam > 1 + tol for lam in (l0, l1, l2)):
        raise ModelError("Gamma correction requires all three nontrivial eigenvalues in (0,1]")
    return Observation(omega, (ac, ag, at, cg), p, r, q1, q2, s1, s2,
                       m11, m22, m12, min(l0, 1.0), min(l1, 1.0), min(l2, 1.0))


def gamma_forward(alpha: float, x: float) -> float:
    return math.exp(-alpha * math.log1p(x / alpha))


def gamma_inverse(alpha: float, lam: float) -> float:
    return alpha * math.expm1(-math.log(lam) / alpha)


def _odd_function(h11: float, h22: float, h12: float, alpha: float) -> tuple[float, float, float]:
    gap = math.hypot(h11 - h22, 2 * h12)
    x1, x2 = (h11 + h22 - gap) / 2, (h11 + h22 + gap) / 2
    l1, l2 = gamma_forward(alpha, max(x1, 0.0)), gamma_forward(alpha, max(x2, 0.0))
    if gap == 0:
        return l1, l1, 0.0
    slope = (l2 - l1) / gap
    return l1 + slope * (h11 - x1), l1 + slope * (h22 - x1), slope * h12


def forward_summary(omega: float, x: float, y: float, z: float, alpha: float) -> tuple[float, ...]:
    """Forward population formula, useful for examples and residual checks."""
    if not (0 < omega < 1 and alpha > 0 and min(x, y, z) >= 0):
        raise ModelError("forward model requires interior composition, positive shape, nonnegative rates")
    v, u = 1 - omega, x + y
    g = omega / v
    m11, m22, m12 = _odd_function(u + 2 * z, g * u + 2 * z,
                                 -math.sqrt(g) * (x - y), alpha)
    l0 = gamma_forward(alpha, u / v)
    p = omega * v * (1 - l0) - math.sqrt(omega * v) * m12
    r = omega * v * (1 - l0) + math.sqrt(omega * v) * m12
    q1 = omega * (omega + v * l0 - m11) / 2
    q2 = v * (v + omega * l0 - m22) / 2
    d = p + r + q1 + q2
    return d - r / 2, d - p / 2, d - q1, d - q2


def fit_known_shape(obs: Observation, alpha: float, *, tol: float = 5e-9) -> dict:
    """Invert the known-shape mixture and validate the complete physical TK4 model."""
    if not math.isfinite(alpha) or alpha <= 0:
        raise ModelError("Gamma shape must be finite and positive")
    try:
        x0, x1, x2 = [gamma_inverse(alpha, l) for l in (obs.lambda0, obs.lambda1, obs.lambda2)]
    except OverflowError as exc:
        raise ModelError("inverse correction overflowed at this shape/eigenvalue") from exc
    if not all(math.isfinite(x) for x in (x0, x1, x2)):
        raise ModelError("inverse correction is not finite at this shape/eigenvalue")
    gap = obs.lambda1 - obs.lambda2
    if gap == 0:
        h11, h22, h12 = x1, x1, 0.0
    else:
        slope = (x2 - x1) / gap
        h11 = x1 + slope * (obs.lambda1 - obs.m11)
        h22 = x1 + slope * (obs.lambda1 - obs.m22)
        h12 = -slope * obs.m12
    omega, v = obs.omega, 1 - obs.omega
    g = omega / v
    u = v * x0
    diff = -h12 / math.sqrt(g)
    x, y = (u + diff) / 2, (u - diff) / 2
    z1, z2 = (h11 - u) / 2, (h22 - g * u) / 2
    scale = max(1.0, x0, x1, x2)
    if abs(z1 - z2) > tol * scale:
        raise ModelError("inverted complementary rates differ: the candidate is not TK4")
    z = (z1 + z2) / 2
    if min(x, y, z) < -tol * scale:
        raise ModelError("inverted generator has a negative off-diagonal rate")
    # Only floating-point roundoff below the declared tolerance is truncated.
    x, y, z = max(x, 0.0), max(y, 0.0), max(z, 0.0)
    reproduced = forward_summary(omega, x, y, z, alpha)
    residual = max(abs(a - b) for a, b in zip(reproduced, obs.mismatch))
    if residual > tol:
        raise ModelError("reconstructed generator fails the full forward-summary residual check")
    distance = (x1 + x2 + (8 * omega * v - 1) * x0) / 4
    return {"status": "numerical-physical-fit", "alpha": alpha, "distance": distance,
            "scaled_rates": {"A_to_C": x, "A_to_G": y, "complementary": z,
                             "C_to_A": g * x, "C_to_T": g * y},
            "decays": [x0, x1, x2], "eigenvalues": [obs.lambda0, obs.lambda1, obs.lambda2],
            "complementary_rate_residual": abs(z1 - z2),
            "forward_summary_max_residual": residual,
            "verification": "floating-point checks; not a certified enclosure or confidence interval"}


def _log_expm1(t: float) -> float:
    if t <= 0:
        raise ModelError("log-expm1 argument must be positive")
    return t + math.log1p(-math.exp(-t)) if t > 50 else math.log(math.expm1(t))


def _log_ratio(a: float, b: float, c: float, r: float) -> float:
    if r == 0:
        return math.log((b - a) / c)
    return a * r + _log_expm1((b - a) * r) - _log_expm1(c * r)


def _log_admissible_sum(a: float, b: float, c: float, r: float) -> float:
    if r == 0:
        return math.log((a + b) / c)
    la, lb = _log_expm1(a * r), _log_expm1(b * r)
    return lb + math.log1p(math.exp(la - lb)) - _log_expm1(c * r)


def fit_unknown_shape(obs: Observation, *, iterations: int = 90, tol: float = 5e-9) -> dict:
    """Solve the monotone necessary equation, then validate all physical rates.

    The mathematical domain is an initial interval. Numeric brackets below are
    ordinary doubles; their endpoints are not outward-rounded certificates.
    """
    if iterations < 20:
        raise ModelError("use at least 20 bisection iterations")
    if obs.omega == 0.5:
        raise ModelError("balanced composition: a single pair cannot generally identify Gamma shape")
    if not (0 < obs.lambda2 < obs.lambda1 < 1 and 0 < obs.lambda0 < 1):
        raise ModelError("unknown-shape theorem requires positive, distinct odd decays and positive even decay")
    a, b, c = -math.log(obs.lambda1), -math.log(obs.lambda2), -math.log(obs.lambda0)
    diagonal_difference = obs.m11 - obs.m22
    if diagonal_difference == 0:
        raise ModelError("zero odd-block diagonal difference is incompatible with an unequal-composition fit")
    kappa = (2 * obs.omega - 1) * (obs.lambda1 - obs.lambda2) / diagonal_difference
    if not math.isfinite(kappa) or kappa <= 0:
        raise ModelError("the fitting constant must be finite and positive")
    target = math.log(kappa)
    if target <= _log_ratio(a, b, c, 0):
        raise ModelError("no finite positive shape: target is at or below the constant-rate boundary")
    lo, hi = 0.0, 1.0
    if c > b:
        if a + b <= c:
            raise ModelError("the nonnegative complementary-rate domain is empty")
        for _ in range(1024):
            if _log_admissible_sum(a, b, c, hi) <= 0:
                break
            hi *= 2
        else:
            raise ModelError("could not bracket the admissibility boundary in floating point")
        domain_lo, domain_hi = 0.0, hi
        for _ in range(iterations):
            mid = (domain_lo + domain_hi) / 2
            if _log_admissible_sum(a, b, c, mid) >= 0:
                domain_lo = mid
            else:
                domain_hi = mid
        hi = domain_hi
        if target > _log_ratio(a, b, c, hi) + tol:
            raise ModelError("the scalar target lies beyond the nonnegative complementary-rate domain")
    else:
        for _ in range(1024):
            if _log_ratio(a, b, c, hi) >= target:
                break
            hi *= 2
        else:
            raise ModelError("could not bracket inverse shape in floating point")
    for _ in range(iterations):
        mid = (lo + hi) / 2
        if _log_ratio(a, b, c, mid) < target:
            lo = mid
        else:
            hi = mid
    inverse_shape = (lo + hi) / 2
    if inverse_shape == 0:
        raise ModelError("inverse shape underflowed")
    result = fit_known_shape(obs, 1 / inverse_shape, tol=tol)
    result.update({"mode": "unknown-shape", "inverse_shape": inverse_shape,
                   "inverse_shape_numeric_bracket": [lo, hi], "kappa": kappa,
                   "near_balanced_composition": abs(2 * obs.omega - 1) < 0.02,
                   "note": "population identifiability does not ensure stable inference near omega=1/2"})
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--omega", type=float, required=True, help="A+T stationary frequency")
    parser.add_argument("--mismatch", type=float, nargs=4, required=True, metavar=("AC", "AG", "AT", "CG"))
    parser.add_argument("--alpha", type=float, help="known Gamma shape; omit to infer shape")
    args = parser.parse_args()
    try:
        obs = reconstruct(args.omega, args.mismatch)
        result = fit_known_shape(obs, args.alpha) if args.alpha is not None else fit_unknown_shape(obs)
        result["input"] = {"omega": obs.omega, "population_mismatch": list(obs.mismatch)}
        print(json.dumps(result, indent=2, sort_keys=True, allow_nan=False))
    except (ModelError, OverflowError, ZeroDivisionError) as exc:
        parser.exit(2, f"model error: {exc}\n")


if __name__ == "__main__":
    main()
