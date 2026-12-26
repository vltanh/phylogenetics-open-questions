#!/usr/bin/env python3
"""Two-SOCP weighted median reduction for Euclidean books.

Numerical optimization is an illustration, never an exact certificate.
The companion exact_verify.py checks symbolic certificates independently.
"""
from __future__ import annotations
from dataclasses import dataclass
import argparse
import json
from pathlib import Path
import numpy as np
from scipy import sparse


@dataclass(frozen=True)
class Data:
    x: np.ndarray
    y: np.ndarray
    page: np.ndarray
    weight: np.ndarray
    labels: tuple

    @staticmethod
    def from_dict(raw):
        x = np.asarray(raw["spine"], dtype=float)
        y = np.asarray(raw["normal"], dtype=float)
        p = np.asarray(raw["page"])
        w = np.asarray(raw.get("weight", [1] * len(p)), dtype=float)
        if x.ndim != 2 or y.ndim != 2 or len(x) != len(y) or len(x) != len(p):
            raise ValueError("spine and normal must be equally long rectangular arrays")
        if w.shape != (len(p),) or np.any(w < 0) :
            raise ValueError("nonnegative weights are required")
        if not all(np.all(np.isfinite(a)) for a in (x, y, w)):
            raise ValueError("coordinates and weights must be finite")
        labels = tuple(raw.get("labels", dict.fromkeys(p.tolist())))
        if not set(p.tolist()).issubset(labels):
            raise ValueError("every observed page must be listed")
        return Data(x, y, p, w, labels)


def loss(D, label, x, y):
    dx = D.x - x
    radial = np.linalg.norm(y) + np.linalg.norm(D.y, axis=1)
    sq = np.sum(dx * dx, axis=1) + radial * radial
    own = D.page == label
    sq[own] = np.sum(dx[own] ** 2, axis=1) + np.sum((D.y[own] - y) ** 2, axis=1)
    return float(D.weight @ np.sqrt(np.maximum(sq, 0)))


def spine_loss(D, x):
    return float(D.weight @ np.sqrt(np.sum((D.x - x) ** 2, axis=1) + np.sum(D.y ** 2, axis=1)))


def balance(D, x, atom_tol=0.0):
    r = np.sqrt(np.sum((D.x - x) ** 2, axis=1) + np.sum(D.y ** 2, axis=1))
    atom = r <= atom_tol
    q = np.divide(D.weight, r, out=np.zeros_like(r), where=~atom)
    g = np.sum(q[:, None] * (x - D.x), axis=0)
    a = float(np.sum(D.weight[atom]))
    masses = q * np.linalg.norm(D.y, axis=1)
    A = float(np.sum(masses))
    P = {j: np.sum(q[D.page == j, None] * D.y[D.page == j], axis=0) for j in D.labels}
    Aj = {j: float(np.sum(masses[D.page == j])) for j in D.labels}
    b = {j: A - Aj[j] - float(np.linalg.norm(P[j])) for j in D.labels}
    eta = float(np.sqrt(max(0.0, a * a - float(g @ g))))
    return {"g": g, "atom_mass": a, "eta": eta, "mass": A, "page_mass": Aj,
            "page_vector": P, "slope": b, "spine_residual": max(0., np.linalg.norm(g) - a)}


def _conic_solve(D, label=None):
    """Build Clarabel cones directly; label=None is the spine program."""
    import clarabel
    n, d = D.x.shape
    m = D.y.shape[1]
    is_spine = label is None
    ystart = d
    ridx = d + m
    zstart = d if is_spine else ridx + 1
    nvar = zstart + n
    rows, rhs, cones, blocks = [], [], [], []

    def cone(coeff, const):
        start = len(rhs)
        rows.extend(-coeff)
        rhs.extend(const)
        cones.append(clarabel.SecondOrderConeT(len(const)))
        return slice(start, len(rhs))

    for i in range(n):
        own = not is_spine and D.page[i] == label
        dim = d + (m if own else 1)
        coeff = np.zeros((dim + 1, nvar))
        const = np.zeros(dim + 1)
        coeff[0, zstart + i] = 1
        coeff[1:1+d, :d] = np.eye(d)
        const[1:1+d] = -D.x[i]
        if own:
            coeff[1+d:, ystart:ystart+m] = np.eye(m)
            const[1+d:] = -D.y[i]
        else:
            const[-1] = np.linalg.norm(D.y[i])
            if not is_spine:
                coeff[-1, ridx] = 1
        blocks.append(cone(coeff, const))
    if not is_spine:
        coeff = np.zeros((m + 1, nvar))
        coeff[0, ridx] = 1
        coeff[1:, ystart:ystart+m] = np.eye(m)
        cone(coeff, np.zeros(m + 1))
    c = np.zeros(nvar)
    c[zstart:] = D.weight
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-10
    settings.tol_gap_rel = 1e-10
    settings.tol_feas = 1e-10
    solver = clarabel.DefaultSolver(sparse.csc_matrix((nvar, nvar)), c,
        sparse.csc_matrix(np.asarray(rows)), np.asarray(rhs), cones, settings)
    sol = solver.solve()
    if str(sol.status) not in ("Solved", "AlmostSolved"):
        raise RuntimeError(f"SOCP status: {sol.status}")
    v = np.asarray(sol.x)
    x = v[:d]
    y = np.zeros(m) if is_spine else v[ystart:ystart+m]
    result = {"x": x, "y": y, "objective": spine_loss(D, x) if is_spine else loss(D, label, x, y),
              "status": str(sol.status), "iterations": sol.iterations,
              "solver_primal": sol.obj_val, "solver_dual": sol.obj_val_dual}
    if not is_spine:
        alpha, beta, gamma = np.zeros((n, d)), np.zeros((n, m)), np.zeros(n)
        dz = np.asarray(sol.z)
        for i, block in enumerate(blocks):
            tail = -dz[block][1:]
            alpha[i] = tail[:d]
            if D.page[i] == label:
                beta[i] = tail[d:]
            else:
                gamma[i] = tail[-1]
        result["dual"] = {"alpha": alpha, "beta": beta, "gamma": gamma}
    return result


def refine_spine(D, x):
    """Polish the smooth spine gradient after the conic solve."""
    x=x.copy()
    for _ in range(16):
        dx=x-D.x
        r=np.sqrt(np.sum(dx*dx,axis=1)+np.sum(D.y*D.y,axis=1))
        if np.any(r<1e-12):
            break
        g=np.sum((D.weight/r)[:,None]*dx,axis=0)
        if np.linalg.norm(g)<1e-10:
            break
        H=np.eye(len(x))*np.sum(D.weight/r)-np.einsum("i,ij,ik->jk",D.weight/r**3,dx,dx)
        direction=np.linalg.lstsq(H,-g,rcond=None)[0]
        old=spine_loss(D,x)
        accepted=False
        for power in range(24):
            candidate=x+2.**(-power)*direction
            if spine_loss(D,candidate)<=old+1e-13*max(1.,old):
                x=candidate
                accepted=True
                break
        if not accepted:
            break
    return x


def solve(D, selection_tol=2e-6):
    if not np.any(D.weight > 0):
        return {"x": np.zeros(D.x.shape[1]), "y": np.zeros(D.y.shape[1]),
                "objective": 0.0, "page": D.labels[0], "socp_calls": 0,
                "selected_page": None, "exactly_certified": True,
                "note": "All weights are zero, so every point is a median."}
    spine = _conic_solve(D)
    x = spine["x"]
    # Nonsmooth atoms are tested at their exact input coordinates, rather than
    # being created by a tolerance in a denominator.
    for i in range(len(D.weight)):
        if np.all(D.y[i] == 0) and np.linalg.norm(D.x[i] - x) <= 1e-4:
            test = balance(D, D.x[i])
            if test["spine_residual"] <= 1e-12:
                x = D.x[i].copy()
                break
    if balance(D,x)["atom_mass"]==0:
        x=refine_spine(D,x)
    bal = balance(D, x)
    selected = [j for j in D.labels if bal["slope"][j] < -bal["eta"] - selection_tol]
    if len(selected) > 1:
        raise ArithmeticError("numerical spine accuracy insufficient for a unique page")
    if bal["spine_residual"] > 5e-5:
        raise ArithmeticError("spine stationarity residual exceeds tolerance")
    if selected:
        label = selected[0]
        result = _conic_solve(D, label)
        result.update(page=label, socp_calls=2, selected_page=label)
    else:
        label = D.labels[0]
        result = dict(x=x, y=np.zeros(D.y.shape[1]), objective=spine_loss(D, x),
                      page=label, socp_calls=1, selected_page=None)
    result["balance"] = bal
    result["spine_x"] = x
    result["exactly_certified"] = False
    result["boundary_tolerance"] = selection_tol
    result["note"] = "Floating-point illustration; use exact_verify.py for exact symbolic certificates."
    return result


def jsonable(v):
    if isinstance(v, np.ndarray):
        return v.tolist()
    if isinstance(v, np.generic):
        return v.item()
    if isinstance(v, dict):
        return {str(k): jsonable(x) for k, x in v.items()}
    if isinstance(v, (list, tuple)):
        return [jsonable(x) for x in v]
    return v


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    data = Data.from_dict(json.loads(args.input.read_text()))
    print(json.dumps(jsonable(solve(data)), indent=2))
