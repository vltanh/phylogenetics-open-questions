#!/usr/bin/env python3
"""Weighted-locus METAL + neighbor joining and an a-priori guarantee calculator.

JSON input: loci is a list of taxon-to-ACGT-sequence objects. Optional weighting
is equal (default) or sites. Optional envelope fields are decay_min, decay_max,
coal_min, coal_max, min_internal_time, diameter, and error_probability.
Decay is 4/3 times the conventional JC69 substitution rate.
"""
import argparse
import json
import math
from itertools import combinations

def nj(taxa, d):
    names = {i: "'" + t.replace("'", "''") + "'" for i, t in enumerate(taxa)}
    active = list(names)
    distances = {tuple(sorted((i, j))): d[tuple(sorted((taxa[i], taxa[j])))]
                 for i, j in combinations(active, 2)}
    get = lambda i, j: 0.0 if i == j else distances[tuple(sorted((i, j)))]
    next_id = len(active)
    while len(active) > 3:
        count = len(active)
        rows = {i: sum(get(i, j) for j in active) for i in active}
        i, j = min(combinations(active, 2), key=lambda ij:
                   ((count - 2) * get(*ij) - rows[ij[0]] - rows[ij[1]], ij))
        dij = get(i, j)
        limb_i = (dij + (rows[i] - rows[j]) / (count - 2)) / 2
        limb_j = dij - limb_i
        rest = [k for k in active if k not in (i, j)]
        for k in rest:
            distances[tuple(sorted((next_id, k)))] = (get(i, k) + get(j, k) - dij) / 2
        names[next_id] = f"({names[i]}:{limb_i:.10g},{names[j]}:{limb_j:.10g})"
        active = rest + [next_id]
        next_id += 1
    a, b, c = active
    la = (get(a, b) + get(a, c) - get(b, c)) / 2
    lb, lc = get(a, b) - la, get(a, c) - la
    return f"({names[a]}:{la:.10g},{names[b]}:{lb:.10g},{names[c]}:{lc:.10g});"

def guarantee(env, n, effective_loci):
    rlo, rhi = float(env['decay_min']), float(env['decay_max'])
    clo, chi = float(env['coal_min']), float(env['coal_max'])
    f, diameter = float(env['min_internal_time']), float(env['diameter'])
    error = float(env.get('error_probability', 0.05))
    if not (0 < rlo <= rhi and 0 < clo <= chi and 0 < f <= diameter and 0 < error < 1):
        raise ValueError('Require positive ordered rate bounds, 0<f<=diameter and 0<error<1.')
    beta = math.log1p((2 * rlo / chi) * (-math.expm1(-clo * f))) / 2
    rho = math.exp(-rhi * diameter) * clo / (clo + 2 * rhi)
    radius = rho * (-math.expm1(-beta / 4))
    need = math.inf if radius == 0 else 8 * math.log(n * (n - 1) / error) / (9 * radius * radius)
    return dict(minimum_normalized_internal_length=beta, minimum_correlation=rho,
                correlation_radius=radius, required_effective_loci=None if not math.isfinite(need) else need,
                sufficient_bound_met=effective_loci >= need, error_probability=error,
                condition='Conditional on the supplied envelope and independent-population-rate model.')

def infer(data):
    loci = data.get('loci')
    if not isinstance(loci, list) or not loci or not all(isinstance(x, dict) for x in loci):
        raise ValueError('loci must be a nonempty list of taxon-to-sequence objects.')
    taxa = sorted(loci[0])
    if len(taxa) < 3:
        raise ValueError('At least three taxa are required.')
    lengths = []
    for locus in loci:
        if sorted(locus) != taxa:
            raise ValueError('Every locus must contain exactly the same taxa.')
        if not all(isinstance(locus[t], str) for t in taxa):
            raise ValueError('Every sequence must be a string.')
        lens = {len(locus[t]) for t in taxa}
        if len(lens) != 1 or 0 in lens:
            raise ValueError('Each locus must have one positive common sequence length.')
        if any(set(locus[t]) - set('ACGT') for t in taxa):
            raise ValueError('Only uppercase ACGT is supported; no implicit missing-data deletion.')
        lengths.append(lens.pop())
    weighting = data.get('weighting', 'equal')
    if weighting == 'equal':
        weights = [1 / len(loci)] * len(loci)
    elif weighting == 'sites':
        weights = [k / sum(lengths) for k in lengths]
    else:
        raise ValueError('weighting must be equal or sites.')
    distances, saturated, correlations = {}, [], []
    for a, b in combinations(taxa, 2):
        mismatch = sum(w * sum(x != y for x, y in zip(loc[a], loc[b])) / k
                       for w, k, loc in zip(weights, lengths, loci))
        q = 1 - 4 * mismatch / 3
        if q <= 0:
            saturated.append([a, b])
        else:
            distances[a, b] = -math.log(q)
            correlations.append(q)
    effective = 1 / sum(w * w for w in weights)
    out = dict(taxa=taxa, loci=len(loci), sites=sum(lengths), weighting=weighting, effective_loci=effective)
    if saturated:
        out.update(status='saturated', saturated_pairs=saturated,
                   explanation='Some empirical JC correlations are nonpositive; finite distances are undefined.')
    else:
        out.update(status='ok', newick=nj(taxa, distances), minimum_empirical_correlation=min(correlations),
                   branch_length_units='minus log JC correlation; multiply by 3/4 for JC units')
    if 'envelope' in data:
        out['a_priori_bound'] = guarantee(data['envelope'], len(taxa), effective)
    return out

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', help='JSON alignment input')
    parser.add_argument('--weighting', choices=('equal', 'sites'),
                        help='Override the JSON locus weighting')
    args = parser.parse_args()
    try:
        with open(args.input, encoding='utf8') as stream:
            data = json.load(stream)
        if args.weighting is not None:
            data['weighting'] = args.weighting
        result = infer(data)
    except (ValueError, KeyError, TypeError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2, allow_nan=False))

if __name__ == '__main__':
    main()
