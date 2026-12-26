"""Estimate a discrete site-rate law and an unrooted tree from pairwise spectra."""
import argparse
import itertools
import json
import math
from dataclasses import dataclass

import numpy as np
from scipy.linalg import null_space
from scipy.optimize import least_squares, nnls
from scipy.special import gammainc, gammaincc, gammaincinv, logsumexp, softmax
from scipy.stats import qmc


def read_alignment(path, alphabet):
    if len(alphabet) < 2 or len(set(alphabet)) != len(alphabet):
        raise ValueError("alphabet must contain distinct character states")
    labels, rows = [], []
    with open(path, encoding="utf8") as source:
        for raw in source:
            line = raw.strip()
            if line.startswith(">"):
                labels.append(line[1:].strip())
                rows.append([])
            elif line:
                if not rows:
                    raise ValueError("a FASTA header must precede each sequence")
                rows[-1].append(line.upper())
    seqs = ["".join(row) for row in rows]
    if len(labels) < 3 or len(set(labels)) != len(labels) or not all(labels):
        raise ValueError("at least three distinct nonempty taxon labels are required")
    if len(set(map(len, seqs))) != 1 or not seqs[0]:
        raise ValueError("expected nonempty, aligned sequences of equal length")
    codes = {state: i for i, state in enumerate(alphabet)}
    try:
        return labels, np.array([[codes[c] for c in seq] for seq in seqs])
    except KeyError as exc:
        raise ValueError(f"unrecognized alignment state {exc.args[0]!r}") from exc


def pair_tables(data, states):
    n, length = data.shape
    pi = np.bincount(data.ravel(), minlength=states) / data.size
    tables = [np.bincount(states * data[i] + data[j], minlength=states**2)
              .reshape(states, states) / length for i, j in itertools.combinations(range(n), 2)]
    return pi, np.array(tables)


def gamma_classes(shape, k):
    if shape <= 0 or k < 2:
        raise ValueError("a positive shape and at least two gamma categories are required")
    edges = np.r_[0., gammaincinv(shape, np.arange(1, k) / k), np.inf]
    # Integrating x against Gamma(shape, rate=shape) shifts the incomplete-gamma index.
    lower = np.diff(gammainc(shape + 1, edges))
    upper = -np.diff(gammaincc(shape + 1, edges))
    return k * np.where(gammainc(shape + 1, edges[:-1]) < .5, lower, upper)


def rate_law(params, k, family, invariant):
    p = params[-1] if invariant else 0.
    if family == "gamma":
        weights = np.full(k, 1 / k)
        rates = gamma_classes(np.exp(params[0]), k)
    else:
        weights = softmax(np.r_[params[:k-1], 0.])
        gaps = params[k-1:2*k-2]
        log_rates = np.r_[0., np.cumsum(np.logaddexp(0., gaps))]
        rates = np.exp(log_rates - logsumexp(log_rates, b=weights))
    return np.r_[p, (1-p)*weights], np.r_[0., rates / (1-p)]


@dataclass
class RateCurve:
    p: float
    shape: float | None
    weights: np.ndarray | None
    rates: np.ndarray | None

    def value(self, t):
        if self.rates is None:
            log_term = np.log1p(np.asarray(t) / ((1-self.p)*self.shape))
            return self.p + (1-self.p)*np.exp(-self.shape*log_term)
        return np.sum(np.exp(-np.asarray(t)[..., None]*self.rates)*self.weights, axis=-1)

    def sensitivity(self, t):
        if self.rates is None:
            return np.exp(-(self.shape+1)*np.log1p(t/((1-self.p)*self.shape)))
        return np.sum((self.weights*self.rates)*np.exp(-t[..., None]*self.rates), axis=-1)

    def inverse(self, y, cap):
        floor = self.value(cap)
        if self.rates is None:
            bounded = np.clip(y, floor, 1.)
            log_ratio = np.log((bounded-self.p)/(1-self.p))
            return np.clip((1-self.p)*self.shape*np.expm1(-log_ratio/self.shape), 0., cap)
        lo = np.zeros_like(y)
        hi = np.full_like(y, cap, dtype=float)
        for _ in range(49):
            mid = (lo + hi) / 2
            right = self.value(mid) > y
            lo = np.where(right, mid, lo)
            hi = np.where(right, hi, mid)
        return np.where(y >= 1, 0., np.where(y <= floor, cap, (lo+hi)/2))


def curve_for(params, k, family, invariant):
    p = float(params[-1]) if invariant else 0.
    shape = float(np.exp(params[0])) if family != "free" else None
    if family == "continuous":
        return RateCurve(p, shape, None, None)
    weights, rates = rate_law(params, k, family, invariant)
    return RateCurve(p, shape, weights, rates)


def spectra(pi, tables):
    if np.min(pi) <= 0:
        raise ValueError("every alphabet state must occur in the alignment")
    root = np.sqrt(pi)
    basis = null_space(root[None, :])
    sym = (tables + tables.transpose(0, 2, 1)) / (2 * np.outer(root, root))
    # All population matrices commute. A single pooled eigensystem avoids ordering
    # noisy modes separately on every pair, including nearly saturated pairs.
    _, vec = np.linalg.eigh(basis.T @ sym.mean(axis=0) @ basis)
    common = (basis @ vec)[:, ::-1]
    values = np.diagonal(common.T @ sym @ common, axis1=1, axis2=2)
    return values, np.broadcast_to(common, (len(tables), *common.shape))


def anchor_indices(n):
    pairs = list(itertools.combinations(range(n), 2))
    ix = {pair: i for i, pair in enumerate(pairs)}
    if n <= 12:
        quartets = itertools.combinations(range(n), 4)
    else:
        triples = [(0, 1, 2), (0, n//2, n-1), (n-3, n-2, n-1)]
        quartets = sorted({tuple(sorted((*triple, x))) for triple in triples
                           for x in range(n) if x not in triple})
    return np.array([[[ix[a,b], ix[c,d]], [ix[a,c], ix[b,d]], [ix[a,d], ix[b,c]]]
                     for a, b, c, d in quartets], dtype=int).reshape(-1, 3, 2)


def fit_law(values, n, k, family, invariant, bounds, cap, trials, mesh):
    anchor = anchor_indices(n)
    def residual(params):
        curve = curve_for(params, k, family, invariant)
        times = curve.inverse(values, cap)
        clip_error = values - curve.value(times)
        slow = times[:, 0]
        # All 2-by-2 minors vanish exactly when the inverse-time columns are proportional.
        norm2 = slow @ slow
        rank_error = norm2 * times[:, 1:] - slow[:, None] * (slow @ times[:, 1:])
        sensitivity = curve.sensitivity(times)
        sums = np.sort(slow[anchor].sum(axis=2), axis=1)
        quartet_weight = np.min(sensitivity[:, 0][anchor], axis=(1, 2))
        return np.r_[clip_error.ravel(), (sensitivity[:, 1:] * rank_error / (1 + norm2)).ravel(),
                     quartet_weight * (sums[:, 2] - sums[:, 1])]
    if not bounds:
        fixed = np.array([], dtype=float)
        return fixed, float(np.linalg.norm(residual(fixed)))
    lo, hi = np.asarray(bounds, dtype=float).T
    points = qmc.scale(qmc.Halton(len(lo), scramble=False).random(trials), lo, hi)
    points = np.vstack((points, (lo+hi)/2))
    if mesh:
        axes = [np.linspace(a, b, mesh+1) for a, b in zip(lo, hi)]
        points = np.vstack((points, list(itertools.product(*axes))))
    if invariant:
        on_face = points[:min(5, len(points))].copy()
        on_face[:, -1] = 0.
        points = np.vstack((points, on_face))
    losses = [np.linalg.norm(residual(point)) for point in points]
    ranked = np.argsort(losses)
    best = points[ranked[0]]
    error = losses[ranked[0]]
    for i in ranked[:min(5, len(ranked))]:
        fit = least_squares(residual, points[i], bounds=(lo, hi), jac="3-point",
                            ftol=1e-14, xtol=1e-14, gtol=1e-15, x_scale="jac", max_nfev=400)
        candidate = np.linalg.norm(fit.fun)
        if candidate < error:
            best, error = fit.x, candidate
    return best, float(error)


def tree_from_distances(labels, distances):
    """Neighbor joining, followed by a nonnegative least-squares path-length fit."""
    n = len(labels)
    pairs = list(itertools.combinations(range(n), 2))
    m = np.zeros((2*n, 2*n))
    for (i, j), d in zip(pairs, distances):
        m[i, j] = m[j, i] = d
    active = list(range(n))
    edges = []
    parent = n
    while len(active) > 3:
        sums = {i: m[i, active].sum() for i in active}
        a, b = min(itertools.combinations(active, 2),
                   key=lambda ij: (len(active)-2)*m[ij] - sums[ij[0]] - sums[ij[1]])
        active = [z for z in active if z not in (a, b)]
        for z in active:
            m[parent, z] = m[z, parent] = (m[a,z] + m[b,z] - m[a,b]) / 2
        edges.extend([(parent, a), (parent, b)])
        active.append(parent)
        parent += 1
    edges.extend((parent, z) for z in active)
    adjacency = [[] for _ in range(parent + 1)]
    for e, (a, b) in enumerate(edges):
        adjacency[a].append((b, e))
        adjacency[b].append((a, e))
    def visit(z, previous, path):
        if z < n and previous != -1:
            yield z, path
        for child, e in adjacency[z]:
            if child != previous:
                yield from visit(child, z, path + [e])
    incidence = np.zeros((len(pairs), len(edges)))
    pair_index = {pair: q for q, pair in enumerate(pairs)}
    for i in range(n):
        for j, path in visit(i, -1, []):
            if j > i:
                incidence[pair_index[i, j], path] = 1
    lengths, err = nnls(incidence, distances)
    def render(z, prev):
        if z < n:
            return "'" + labels[z].replace("'", "''") + "'"
        return "(" + ",".join(render(c, z) + f":{lengths[e]:.10g}"
                               for c, e in adjacency[z] if c != prev) + ")"
    return render(parent, -1) + ";", float(err)


def estimate(labels, pi, tables, *, k=4, family="gamma", invariant=True, trials=32,
             cap=20., shape_bounds=(.2, 10.), log_bound=4., p_max=.8, mesh=0):
    if len(labels) < 3 or family not in ("gamma", "free", "continuous") or trials < 1:
        raise ValueError("expected at least three taxa, a supported family, and positive trials")
    if k < (1 if family == "free" else 2):
        raise ValueError("free rates require at least one class and discrete gamma at least two")
    if not (0 < cap < np.inf and 0 < shape_bounds[0] < shape_bounds[1] < np.inf
            and 0 < p_max < 1 and 0 < log_bound < np.inf):
        raise ValueError("invalid search bounds")
    bounds = ([np.log(shape_bounds)] if family != "free" else
              [(-log_bound, log_bound)] * (2*k-2))
    if invariant:
        bounds.append((0., p_max))
    values, vectors = spectra(pi, tables)
    params, residual = fit_law(values, len(labels), k, family, invariant, bounds, cap, trials, mesh)
    curve = curve_for(params, k, family, invariant)
    t = curve.inverse(values, cap)
    s = t[:, 0]
    if s @ s <= 0:
        raise ValueError("all inferred pair distances are zero")
    sym_per_pair = (vectors * (-t[:, None, :])) @ vectors.transpose(0, 2, 1)
    generator = np.einsum("p,pij->ij", s, sym_per_pair) / (s @ s)
    generator *= np.sqrt(pi)[None, :] / np.sqrt(pi)[:, None]
    np.fill_diagonal(generator, 0.)
    generator = np.maximum(generator, 0.)
    np.fill_diagonal(generator, -generator.sum(axis=1))
    scale = -pi @ np.diag(generator)
    if scale <= 0:
        raise ValueError("recovered substitution process has zero mean rate")
    tree, tree_error = tree_from_distances(labels, scale*s)
    return {"family": family, "positive_classes": k if family != "continuous" else None,
            "shape": curve.shape, "p_invariant": curve.p,
            "rates": None if curve.rates is None else curve.rates.tolist(),
            "weights": None if curve.weights is None else curve.weights.tolist(),
            "pi": pi.tolist(), "Q": (generator / scale).tolist(), "newick": tree,
            "pair_distances": (scale*s).tolist(), "calibration_residual": residual,
            "tree_distance_residual": tree_error}


def select_gamma(labels, pi, tables, sites, **options):
    """Compare continuous gamma and a growing prefix of discrete category counts."""
    max_classes = 2 + int(math.log2(max(1., math.log2(sites+1))))
    mesh = math.ceil(sites**.125)
    penalty = 1e-4 * sites**(-.125)
    candidates = []
    best = None
    best_score = math.inf
    for order in range(1, max_classes+1):
        family = "continuous" if order == 1 else "gamma"
        result = estimate(labels, pi, tables, k=max(2, order), family=family,
                          mesh=mesh, **options)
        score = result["calibration_residual"]**2 + penalty*order
        candidates.append({"family": family, "positive_classes": result["positive_classes"],
                           "score": score, "residual": result["calibration_residual"]})
        if score < best_score:
            best_score, best = score, result
    best["model_comparison"] = candidates
    return best


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("alignment", help="aligned FASTA with labelled, complete sequences")
    cli.add_argument("--alphabet", default="ACGT")
    cli.add_argument("--classes", type=int, default=4)
    cli.add_argument("--family", choices=("gamma", "free", "continuous", "select"), default="gamma")
    cli.add_argument("--no-invariant", action="store_true")
    cli.add_argument("--trials", type=int, help="number of deterministic Halton search points")
    cli.add_argument("--shape-bounds", type=float, nargs=2, default=(.2, 10.))
    cli.add_argument("--p-max", type=float, default=.8)
    cli.add_argument("--log-bound", type=float, default=4.)
    cli.add_argument("--cap", type=float, default=20., help="maximum inverse time for every mode")
    args = cli.parse_args()
    try:
        labels, data = read_alignment(args.alignment, args.alphabet)
        pi, tables = pair_tables(data, len(args.alphabet))
        trials = 32 + math.ceil(data.shape[1]**.25) if args.trials is None else args.trials
        options = dict(invariant=not args.no_invariant, trials=trials, cap=args.cap,
                       shape_bounds=args.shape_bounds, p_max=args.p_max, log_bound=args.log_bound)
        if args.family == "select":
            result = select_gamma(labels, pi, tables, data.shape[1], **options)
        else:
            result = estimate(labels, pi, tables, k=args.classes, family=args.family, **options)
    except ValueError as exc:
        cli.error(str(exc))
    result.update(taxa=labels, alphabet=args.alphabet)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
