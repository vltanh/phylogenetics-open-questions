"""Pairwise inference under a shared mean-one site rate."""
import argparse
import itertools
import json
import math
from pathlib import Path

import numpy as np
import rate_models
import nucleotide
from scipy.linalg import null_space
from scipy.optimize import brentq, minimize
from scipy.special import gammainc, gammaincc, gammaincinv, logsumexp


def read_fasta(path, alphabet, complete=True, minimum_taxa=5):
    if len(set(alphabet)) != len(alphabet) or len(alphabet) < 2:
        raise ValueError("alphabet needs at least two distinct states")
    names, seqs = [], []
    for raw in Path(path).read_text().splitlines():
        line = raw.strip()
        if line.startswith(">"):
            names.append(line[1:].strip())
            seqs.append([])
        elif line:
            if not seqs:
                raise ValueError("sequence before first FASTA header")
            seqs[-1].append(line.upper())
    if len(names) < minimum_taxa or len(set(names)) != len(names) or "" in names:
        raise ValueError(f"{minimum_taxa} or more distinct nonempty taxon labels required")
    rows = ["".join(seq) for seq in seqs]
    if len({len(row) for row in rows}) != 1 or not rows[0]:
        raise ValueError("aligned, nonempty sequences required")
    codes = {char: i for i, char in enumerate(alphabet)}
    data = np.array([[codes.get(char, -1) for char in row] for row in rows])
    # Complete columns ensure identical site sampling for all pairs.
    if complete:
        data = data[:, np.all(data >= 0, axis=0)]
    if data.shape[1] == 0:
        raise ValueError("no complete columns in the requested alphabet")
    return names, data


def pair_modes(data, i, j, basis, whitening):
    states = len(whitening)
    joint = np.bincount(states * data[i] + data[j], minlength=states**2)
    joint = joint.reshape(states, states) / data.shape[1]
    return basis.T @ ((joint + joint.T) / (2 * whitening)) @ basis


def similarities(data, states, model, alphabet="ACGT"):
    n, sites = data.shape
    pi = nucleotide.frequencies(np.bincount(data.ravel(), minlength=states), model, alphabet)
    basis = nucleotide.contrast_basis(pi, model, alphabet)
    denom = 1 - pi @ pi
    whitening = np.sqrt(np.outer(pi, pi))
    results = np.eye(n)
    clipped = 0
    for i, j in itertools.combinations(range(n), 2):
        if model == "f81":
            value = 1 - np.mean(data[i] != data[j]) / denom
        else:
            reduced = pair_modes(data, i, j, basis, whitening)
            value = (nucleotide.named_channels(reduced, model).max() if model in nucleotide.NAMED
                     else np.linalg.eigvalsh(reduced)[-1])
        eps = 0.5 / (sites + 1)
        safe = np.clip(value, eps, 1 - eps)
        clipped += int(safe != value)
        results[i, j] = results[j, i] = safe
    return results, pi, clipped


def quartet_pairs(a, b, c, d):
    return (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c)))


def log_integral_gap(q, lo, hi):
    # log of q times the integral of exp(q*x) from lo to hi
    return q * hi + math.log(-math.expm1(-q * (hi - lo)))


def quartet_roots(logs, quartet, shape_bounds):
    """All isolated positive roots inside the requested shape interval."""
    pairs = [sorted(logs[i, j] for i, j in pairing) for pairing in quartet_pairs(*quartet)]
    roots = []
    for left, right in itertools.combinations(pairs, 2):
        (a, b), (c, d) = sorted((left, right), key=lambda pair: pair[1], reverse=True)
        if not (a < c <= d < b):
            continue
        def difference(q):
            if q == 0:
                return math.log(b-d) - math.log(c-a)
            return log_integral_gap(q, d, b) - log_integral_gap(q, a, c)
        if shape_bounds is None:
            if difference(0.) >= 0:
                continue
            lo_q, hi_q = 0., 1.
            while difference(hi_q) < 0:
                hi_q *= 2
                if not math.isfinite(hi_q):
                    raise ValueError("quartet root exceeds numerical range")
        else:
            lo_q, hi_q = 1 / shape_bounds[1], 1 / shape_bounds[0]
        if difference(lo_q) <= 0 <= difference(hi_q):
            roots.append(1 / brentq(difference, lo_q, hi_q, xtol=1e-14, rtol=1e-14))
    return roots


def corrected(logs, shape):
    powers = logs / shape
    if powers.max() >= 700:
        raise ValueError("corrected distances exceed numerical range")
    return shape * np.expm1(powers)


def quartet_loss(dist, quartet_indices):
    a, b, c, d = quartet_indices.T
    sums = np.sort(np.column_stack((dist[a,b]+dist[c,d], dist[a,c]+dist[b,d],
                                    dist[a,d]+dist[b,c])), axis=1)
    scale = max(np.max(dist), 1e-15)
    return np.mean(((sums[:, 2] - sums[:, 1]) / scale)**2)


def calibrate(sim, shape_bounds=(0.05, 50.0), anchors=7):
    """Fit exact candidate roots, scoring them on all quartets of the anchors."""
    if not 0 < shape_bounds[0] < shape_bounds[1] or anchors < 5:
        raise ValueError("positive ordered shape bounds and at least five anchors required")
    sim = np.asarray(sim, dtype=float)
    if (sim.ndim != 2 or sim.shape[0] != sim.shape[1] or len(sim) < 5 or
            not np.all(np.isfinite(sim)) or not np.all((sim > 0) & (sim <= 1)) or
            not np.allclose(sim, sim.T) or not np.allclose(np.diag(sim), 1)):
        raise ValueError("expected a symmetric similarity matrix in (0,1] with diagonal one")
    logs = -np.log(sim)
    size = min(len(sim), anchors)
    anchor_logs = logs[:size, :size]
    quartets = np.array(list(itertools.combinations(range(size), 4)))
    roots = [r for quartet in quartets for r in quartet_roots(anchor_logs, quartet, shape_bounds)]
    if not roots:
        raise ValueError("no isolated quartet root inside the shape bounds")
    def score(shape):
        # Common positive scaling leaves this score invariant and avoids overflow.
        x = anchor_logs / shape
        d = np.exp(x - x.max()) * (-np.expm1(-x))
        return quartet_loss(d, quartets)
    best = min(roots, key=score)
    return best, corrected(logs, best), score(best), len(roots)


def sparse_similarities(readings):
    """Rank first-quartet roots using the nine observed slow-mode similarities."""
    pairs = [ij for ij in itertools.combinations(range(5), 2) if ij != (3,4)]
    expected = {f"{i+1}{j+1}" for i,j in pairs}
    if set(readings) != expected:
        raise ValueError(f"nine pair labels required: {sorted(expected)}")
    sim = np.ones((5,5))
    for i,j in pairs:
        value = float(readings[f"{i+1}{j+1}"])
        if not 0 < value < 1:
            raise ValueError("each off-diagonal similarity must be strictly between zero and one")
        sim[i,j] = sim[j,i] = value
    return sim


def infer_nine(readings, shape_bounds=None):
    if shape_bounds is not None and not 0 < shape_bounds[0] < shape_bounds[1]:
        raise ValueError("positive ordered shape bounds required")
    logs = -np.log(sparse_similarities(readings))
    quartets = np.array([[0,1,2,3], [0,1,2,4]])
    roots = quartet_roots(logs,quartets[0],shape_bounds)
    if not roots:
        raise ValueError("no isolated root from the first quartet")
    records = []
    for shape in roots:
        x = logs/shape
        d = np.exp(x-x.max())*(-np.expm1(-x))
        records.append(dict(gamma_shape=shape, quartet_loss=quartet_loss(d,quartets)))
    return sorted(records,key=lambda entry: entry["quartet_loss"])


def category_means(shape, count):
    bounds = gammaincinv(shape, np.linspace(0, 1, count+1))
    lower = gammainc(shape+1, bounds)
    upper = gammaincc(shape+1, bounds)
    masses = np.where(lower[1:] < .5, np.diff(lower), -np.diff(upper))
    # Use the CDF in the lower tail, including bins whose survival values round to one.
    masses = np.where(lower[:-1] < .25, np.diff(lower), masses)
    rates = count * masses
    if min(rates) <= 0 or not np.all(np.diff(rates) > 0):
        raise ValueError("gamma categories exceed floating-point precision at this shape")
    return rates


def inverse_similarity(values, shape, invariant, rates):
    """Inverse Laplace transform in mean-one units, elementwise."""
    values = np.asarray(values)
    if np.any(values <= invariant) or np.any(values > 1):
        raise ValueError("similarities outside the candidate rate law's range")
    targets = -np.log((values-invariant)/(1-invariant))
    if rates is None:
        return (1-invariant) * corrected(targets, shape)
    # For the positive component, exp(-x*r_min)/k <= L(x) <= exp(-x*r_min).
    hi = targets / rates[0]
    lo = np.maximum(0, (targets - np.log(len(rates))) / rates[0])
    # First shrink a potentially enormous upper bound for small shape parameters.
    step = np.minimum(np.maximum(1., targets), hi)
    for _ in range(1100):
        missing = ((logsumexp(-step[..., None]*rates, axis=-1)-np.log(len(rates))) > -targets) & (step < hi)
        if not np.any(missing):
            break
        step = np.where(missing, np.minimum(2*step,hi), step)
    hi = step
    for _ in range(55):
        mid = (lo+hi)/2
        above = logsumexp(-mid[..., None]*rates, axis=-1)-np.log(len(rates)) > -targets
        lo = np.where(above, mid, lo)
        hi = np.where(above, hi, mid)
    return (1-invariant)*(lo+hi)/2


def fit_family(sim, shape_bounds, anchors, categories, invariant_max, grid_size):
    """Grid minimum of quartet and triangle residuals, refined from the best cells."""
    if categories and categories < 2:
        raise ValueError("discrete gamma requires at least two categories")
    if not (0 < shape_bounds[0] < shape_bounds[1]) or grid_size < 3:
        raise ValueError("positive ordered shape bounds and grid size >= 3 required")
    need = 6 if invariant_max > 0 else 5
    if min(anchors,len(sim)) < need:
        raise ValueError(f"this calibration needs at least {need} anchors")
    if not 0 <= invariant_max < sim[np.triu_indices(len(sim),1)].min():
        raise ValueError("invariant upper bound must be below every pairwise similarity")
    size = min(anchors,len(sim))
    a = sim[:size,:size]
    tri = np.array(list(itertools.combinations(range(size),3))).T
    quartets = np.array(list(itertools.combinations(range(size),4)))
    bounds = [tuple(np.log(shape_bounds))]
    if invariant_max:
        bounds.append((0.,invariant_max))
    def unpack(x):
        shape = np.exp(x[0])
        return shape, (x[1] if invariant_max else 0.), (category_means(shape,categories) if categories else None)
    def objective(x):
        try:
            d = inverse_similarity(a,*unpack(x))
        except (ValueError, FloatingPointError):
            return 1e10
        i,j,k = tri
        sides = np.sort(np.column_stack((d[i,j], d[j,k], d[k,i])),axis=1)
        deficit = np.maximum(0, sides[:,2]-sides[:,1]-sides[:,0])
        return quartet_loss(d,quartets) + np.mean((deficit/max(d.max(),1e-15))**2)
    grid = itertools.product(*(np.linspace(lo,hi,grid_size) for lo,hi in bounds))
    scored = sorted((objective(x),x) for x in grid)
    best, point = scored[0]
    for _, seed in scored[:3]:
        fit = minimize(objective, seed, method="Nelder-Mead", bounds=bounds,
                       options={"xatol":1e-8,"fatol":1e-14,"maxiter":500})
        if fit.fun < best:
            best, point = fit.fun, fit.x
    shape, invariant, rates = unpack(point)
    return shape, invariant, rates, inverse_similarity(sim,shape,invariant,rates), best


def normalized_generator(data, pi, sim, shape, dist, model, invariant=0., rates=None, inverse_fn=None):
    """Estimate a stationary generator and convert slow-mode time to mean changes."""
    if model == "f81":
        relative = np.broadcast_to(pi, (len(pi), len(pi))).copy() - np.eye(len(pi))
    else:
        i, j = min(itertools.combinations(range(len(sim)), 2),
                   key=lambda pair: abs(sim[pair] - 0.65))
        basis = null_space(np.sqrt(pi)[None, :])
        eigenvalues, vectors = np.linalg.eigh(pair_modes(data, i, j, basis, np.sqrt(np.outer(pi, pi))))
        eps = 0.5 / (data.shape[1] + 1)
        values = np.clip(eigenvalues, invariant+eps*(1-invariant), 1-eps*(1-invariant))
        times = inverse_fn(values) if inverse_fn else inverse_similarity(values, shape, invariant, rates)
        modes = basis @ vectors
        symmetric = -(modes * (times / dist[i, j])) @ modes.T
        flux = np.maximum(0, symmetric * np.sqrt(np.outer(pi, pi)))
        np.fill_diagonal(flux, 0)
        relative = flux / pi[:, None]
        np.fill_diagonal(relative, -relative.sum(axis=1))
    factor = -pi @ relative.diagonal()
    if not np.isfinite(factor) or factor <= 0:
        raise ValueError("estimated generator has no positive finite rate")
    return relative / factor, factor


def neighbor_joining(dist, names, return_topology=False):
    """Standard unrooted NJ with negative sample limbs truncated to zero."""
    nodes = list(range(len(names)))
    distances = np.array(dist, copy=True)
    children = {}
    truncated = 0
    while len(nodes) > 3:
        n = len(nodes)
        sums = distances.sum(axis=1)
        criterion = (n - 2) * distances - sums[:, None] - sums[None, :]
        i, j = min(itertools.combinations(range(n), 2), key=lambda ij: criterion[ij])
        parent = len(names) + len(children)
        limb = (distances[i,j] + (sums[i]-sums[j]) / (n-2)) / 2
        other = distances[i,j] - limb
        truncated += int(limb < 0) + int(other < 0)
        children[parent] = [(nodes[i], max(0., limb)), (nodes[j], max(0., other))]
        keep = [k for k in range(n) if k != i and k != j]
        new_col = (distances[i, keep] + distances[j, keep] - distances[i, j]) / 2
        reduced = np.zeros((n-1, n-1))
        reduced[:-1, :-1] = distances[np.ix_(keep, keep)]
        reduced[-1, :-1] = reduced[:-1, -1] = new_col
        nodes, distances = [nodes[k] for k in keep] + [parent], reduced
    root = len(names) + len(children)
    limbs = distances.sum(axis=1) - distances.sum()/4
    truncated += int(np.sum(limbs < 0))
    children[root] = list(zip(nodes, np.maximum(limbs, 0)))
    rendered = {i: "'" + name.replace("'", "''") + "'" for i, name in enumerate(names)}
    for parent, branches in children.items():
        parts = [rendered.pop(child) + f":{length:.9g}" for child, length in branches]
        rendered[parent] = "(" + ",".join(parts) + ")"
    tree = rendered[root] + ";"
    return (tree, truncated, children) if return_topology else (tree, truncated)


def k3p_edges(data, names, children, invert, floor):
    """Recover the three integrated XOR substitution rates on each NJ edge."""
    signs = np.array([[1., 1., -1., -1.], [1., -1., 1., -1.], [1., -1., -1., 1.]])
    distances = []
    clipped = []
    eps = .5/(1+data.shape[1])
    for character in signs:
        scores = character[data]
        raw = scores @ scores.T / data.shape[1]
        safe = np.clip(raw, floor + eps*(1-floor), 1-eps*(1-floor))
        clipped.append(int(np.count_nonzero(np.triu(raw != safe, 1))))
        np.fill_diagonal(safe, 1.)
        distances.append(invert(safe))
    return k3p_edge_rates(np.array(distances), names, children), clipped


def edge_components(D, names, children):
    """Extract edge contributions from vector-valued path distances."""
    neighbors = {i: [] for i in range(len(names)+len(children))}
    for u, branches in children.items():
        for v, _ in branches:
            neighbors[u].append(v)
            neighbors[v].append(u)
    def leaves(start, parent):
        stack, tips = [(start,parent)], []
        while stack:
            node, prev = stack.pop()
            if node < len(names):
                tips.append(node)
            else:
                stack.extend((nbr,node) for nbr in neighbors[node] if nbr != prev)
        return sorted(tips)
    edges = []
    for u, branches in children.items():
        for v,_ in branches:
            a,b = [leaves(w,u)[0] for w in neighbors[u] if w != v]
            side = leaves(v,u)
            if v < len(names):
                mode = (D[:,v,a]+D[:,v,b]-D[:,a,b])/2
            else:
                c,d = [leaves(w,v)[0] for w in neighbors[v] if w != u]
                mode = (D[:,a,c]+D[:,b,d]-D[:,a,b]-D[:,c,d])/2
            edges.append(([names[i] for i in side],mode))
    return edges


def k3p_edge_rates(D, names, children):
    """Invert the three character lengths on each unrooted tree edge."""
    edges = []
    for side,mode in edge_components(D, names, children):
        raw = (mode.sum()-2*mode)/4
        rates = np.maximum(raw, 0.)
        edges.append({"split_side": side, "xor_rates": rates.tolist(),
                      "expected_substitutions": float(rates.sum()),
                      "negative_rates_clipped": int((raw < 0).sum())})
    return edges


def commuting_tables(data, states):
    pi = np.bincount(data.ravel(),minlength=states)/data.size
    if min(pi) <= 0:
        raise ValueError("every state in the supplied alphabet must occur")
    basis = null_space(np.sqrt(pi)[None,:])
    whitening = np.sqrt(np.outer(pi,pi))
    pairs = np.array(list(itertools.combinations(range(len(data)),2)))
    tables = np.stack([pair_modes(data,i,j,basis,whitening) for i,j in pairs])
    return pairs,tables,pi,basis


def commuting_channel(tables, pairs, n, eps):
    # A generic linear combination separates distinct joint signatures in the
    # population. Use bounded weights and a fixed seed for reproducibility.
    weights = np.random.default_rng(31627).uniform(.5,1.5,len(tables))
    combined = np.einsum("i,ijk->jk",weights/weights.sum(),tables)
    vector = np.linalg.eigh(combined)[1][:,-1]
    raw = np.einsum("j,ijk,k->i",vector,tables,vector)
    safe = np.clip(raw,eps,1-eps)
    sim = np.eye(n)
    i,j = pairs.T
    sim[i,j] = sim[j,i] = safe
    return sim,int(np.count_nonzero(safe != raw))


def commuting_edges(tables, pairs, pi, basis, names, invert, floor, eps):
    values, vectors = np.linalg.eigh(tables)
    safe = np.clip(values,floor+eps*(1-floor),1-eps*(1-floor))
    times = invert(safe)
    modes = basis @ vectors
    matrices = (modes * times[:,None,:]) @ modes.transpose(0,2,1)
    n,k = len(names),len(pi)
    i,j = pairs.T
    components = np.zeros((k*k,n,n))
    components[:,i,j] = components[:,j,i] = matrices.reshape(-1,k*k).T
    mean_dist = np.zeros((n,n))
    mean_dist[i,j] = mean_dist[j,i] = np.diagonal(matrices,axis1=1,axis2=2) @ pi
    tree,truncated,children = neighbor_joining(mean_dist,names,return_topology=True)
    edges = []
    for side,mode in edge_components(components,names,children):
        flux = -mode.reshape(k,k)*np.sqrt(np.outer(pi,pi))
        np.fill_diagonal(flux,0.)
        q = np.maximum(flux,0.)/pi[:,None]
        np.fill_diagonal(q,-q.sum(axis=1))
        edges.append({"split_side":side, "integrated_generator":q.tolist(),
                      "expected_substitutions":float(-pi@np.diag(q)),
                      "negative_fluxes_clipped":int(np.count_nonzero(np.triu(flux<0,1)))})
    return tree,truncated,edges,int(np.count_nonzero(safe != values))


def main():
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument("input", help="aligned FASTA or, with --nine-pairs, a JSON object")
    parser.add_argument("--nine-pairs", action="store_true", help="calibrate the selected rate law from nine scalar similarities")
    parser.add_argument("--model", choices=["f81", "gtr", *nucleotide.NAMED, "shared-slow", "k3p", "binary-contrast", "commuting"], default="f81")
    parser.add_argument("--positive-states", help="states assigned +1 in the binary-contrast model")
    parser.add_argument("--rates", choices=["gamma", *rate_models.DEFAULT_BOUNDS], default="gamma")
    parser.add_argument("--alphabet", default="ACGT")
    parser.add_argument("--anchors", type=int, default=7, help="first taxa used for calibration")
    parser.add_argument("--shape-bounds", nargs=2, type=float, default=None)
    parser.add_argument("--categories", type=int, default=0, help="Yang conditional-mean categories, 0 for continuous")
    parser.add_argument("--invariant-max", type=float, default=0., help="fit invariant mass in [0, max]")
    parser.add_argument("--grid-size", type=int, default=9, help="points per fitted dimension for numerical search")
    args = parser.parse_args()
    try:
        if args.model == "binary-contrast" and not args.nine_pairs:
            if not args.positive_states or not set(args.positive_states.upper()) < set(args.alphabet.upper()):
                raise ValueError("--positive-states must be a nonempty proper subset of the alphabet")
        elif args.positive_states:
            raise ValueError("--positive-states applies to binary-contrast FASTA input")
        if args.rates != "gamma" and (args.categories or args.invariant_max):
            raise ValueError("--categories and --invariant-max apply to the gamma rate family")
        if args.nine_pairs:
            if args.categories or args.invariant_max:
                raise ValueError("nine-pair calibration is for continuous gamma with no invariant class")
            readings = json.loads(Path(args.input).read_text())
            if args.rates == "gamma":
                candidates = infer_nine(readings, args.shape_bounds)
            else:
                sim = sparse_similarities(readings)
                quartets = np.array([[0,1,2,3], [0,1,2,4]])
                ranked = rate_models.fit(sim, quartets, args.rates, args.shape_bounds,
                                         args.grid_size, quartet_loss, sparse=True)
                candidates = [{rate_models.PARAMETER[args.rates]: row["parameter"],
                               "quartet_loss": row["quartet_loss"]} for row in ranked]
                if args.rates in ("lognormal", "weibull"):
                    candidates = candidates[:1]
            print(json.dumps({"ranked_candidates": candidates},indent=2))
            return
        shape_bounds = args.shape_bounds or (.05,50.)
        names, data = read_fasta(args.input, args.alphabet.upper())
        if args.model in ("k3p", "binary-contrast"):
            if args.model == "k3p":
                if len(args.alphabet) != 4:
                    raise ValueError("K3P requires four alphabet states")
                contrast = [1., 1., -1., -1.]
            else:
                plus = set(args.positive_states.upper())
                contrast = [1. if state in plus else -1. for state in args.alphabet.upper()]
            signs = np.array(contrast)[data]
            raw = signs @ signs.T / data.shape[1]
            eps = .5/(1+data.shape[1])
            sim = np.clip(raw, eps, 1-eps)
            clipped = int(np.count_nonzero(np.triu(raw != sim, 1)))
            np.fill_diagonal(sim, 1.)
            pi = None
        elif args.model == "commuting":
            pairs,tables,pi,basis = commuting_tables(data,len(args.alphabet))
            eps = .5/(1+data.shape[1])
            sim,clipped = commuting_channel(tables,pairs,len(data),eps)
        else:
            sim, pi, clipped = similarities(data, len(args.alphabet), args.model, args.alphabet.upper())
        invariant, rates, root_count = 0., None, None
        inverse_fn = None
        parameter_out = {}
        if args.rates != "gamma":
            size = min(len(sim), args.anchors)
            if size < 5:
                raise ValueError("at least five calibration anchors required")
            quartets = np.array(list(itertools.combinations(range(size), 4)))
            ranked = rate_models.fit(sim[:size,:size], quartets, args.rates, args.shape_bounds,
                                     args.grid_size, quartet_loss, min_similarity=sim.min())
            parameter, loss = ranked[0]["parameter"], ranked[0]["quartet_loss"]
            inverse_fn = lambda values: rate_models.inverse(values, args.rates, parameter)
            dist, shape = inverse_fn(sim), None
            parameter_out[rate_models.PARAMETER[args.rates]] = parameter
            if args.rates == "invariant":
                invariant = parameter
        elif args.categories or args.invariant_max:
            shape, invariant, rates, dist, loss = fit_family(
                sim, shape_bounds, args.anchors, args.categories, args.invariant_max, args.grid_size)
        else:
            shape, dist, loss, root_count = calibrate(sim, shape_bounds, args.anchors)
        if args.model == "commuting":
            generator = None
            unit = "expected substitutions per site"
        elif args.model in ("k3p", "shared-slow", "binary-contrast"):
            generator, factor = None, 1.
            unit = {"k3p": "first Hadamard character", "binary-contrast": "binary contrast",
                    "shared-slow": "common slow mode"}[args.model]
            if args.model == "k3p":
                pi = np.full(4, .25)  # Stationary law of the edge generators.
        elif args.model in nucleotide.NAMED:
            alphabet = args.alphabet.upper()
            basis = nucleotide.contrast_basis(pi, args.model, alphabet)
            i, j = min(itertools.combinations(range(len(sim)), 2), key=lambda ij: abs(sim[ij]-.65))
            reduced = pair_modes(data, i, j, basis, np.sqrt(np.outer(pi, pi)))
            values = nucleotide.named_channels(reduced, args.model)
            eps = .5/(data.shape[1]+1)
            safe = np.clip(values, invariant+eps*(1-invariant), 1-eps*(1-invariant))
            invert = inverse_fn or (lambda s: inverse_similarity(s, shape, invariant, rates))
            generator, factor, params = nucleotide.named_generator(invert(safe)/dist[i,j], pi, args.model, alphabet)
            parameter_out.update(substitution_model=args.model, alphabet=alphabet,
                                 substitution_parameters=params, clipped_modes=int((values!=safe).sum()))
            unit = "expected substitutions per site"
        else:
            generator, factor = normalized_generator(data, pi, sim, shape, dist, args.model, invariant, rates, inverse_fn)
            unit = "expected substitutions per site"
        if args.model == "commuting":
            invert = inverse_fn or (lambda s: inverse_similarity(s, shape, invariant, rates))
            tree,truncated,edges,mode_clips = commuting_edges(tables,pairs,pi,basis,names,invert,invariant,eps)
            parameter_out.update(commuting_edges=edges, clipped_eigenvalues=mode_clips)
        elif args.model == "k3p":
            tree, truncated, children = neighbor_joining(dist, names, return_topology=True)
            invert = inverse_fn or (lambda s: inverse_similarity(s, shape, invariant, rates))
            edges, counts = k3p_edges(data, names, children, invert, invariant)
            parameter_out.update(k3p_edges=edges, character_clipped_pairs=counts)
        else:
            tree, truncated = neighbor_joining(dist * factor, names)
    except (ValueError, FloatingPointError, RuntimeError) as exc:
        parser.exit(2, f"calibration failed: {exc}\n")
    print(json.dumps(dict(rate_family=args.rates, gamma_shape=shape, invariant_mass=invariant, positive_categories=args.categories or None, tree=tree, stationary=None if pi is None else pi.tolist(),
                          generator=None if generator is None else generator.tolist(), length_unit=unit,
                          complete_columns=data.shape[1], clipped_pairs=clipped,
                          quartet_loss=loss, candidate_roots=root_count,
                          truncated_limbs=truncated) | parameter_out, indent=2))


if __name__ == "__main__":
    main()
