#!/usr/bin/env python3
"""Calibrated CFN placement certificates on finite, weighted reference trees.

Input JSON: edges=[[u,v,length], ...], sequences={leaf:'0101...'},
query='0101...', optional weights={leaf:positive mass}, delta=0.05.
At least two leaves, positive edge lengths, no internal observations.
No fitting of backbone lengths/model/weights to these sites is certified.
"""
from __future__ import annotations
import argparse
import json
import math
from collections import defaultdict


def validate_tree(edges):
    adjacency = defaultdict(list)
    if not edges:
        raise ValueError('at least one edge is required')
    for u, v, length in edges:
        if u == v or not math.isfinite(length) or length <= 0:
            raise ValueError('edges must have distinct endpoints and finite positive lengths')
        adjacency[u].append((v, length))
        adjacency[v].append((u, length))
    root = next(iter(adjacency))
    parent = {root: None}
    order = [root]
    for u in order:
        for v, _ in adjacency[u]:
            if v == parent[u]:
                continue
            if v in parent:
                raise ValueError('input graph is not a tree')
            parent[v] = u
            order.append(v)
    if len(order) != len(adjacency) or len(edges) != len(order)-1:
        raise ValueError('input graph is not a connected tree')
    return dict(adjacency), parent, order


def directed_sums(adjacency, parent, order, node_values, damped):
    """Every component sum in two passes. Keys (u,v) mean u-side of deleted uv."""
    values = {}
    for u in reversed(order):
        p = parent[u]
        if p is not None:
            total = node_values.get(u, 0.0)
            for v, length in adjacency[u]:
                if v != p:
                    total += (math.exp(-2*length) if damped else 1)*values[v, u]
            values[u, p] = total
    for u in order:
        incident = adjacency[u]
        contributions = [(math.exp(-2*length) if damped else 1)*values[v, u]
                         for v, length in incident]
        prefix = [node_values.get(u, 0.0)]
        for c in contributions:
            prefix.append(prefix[-1]+c)
        suffix = [0.0]*(len(incident)+1)
        for i in range(len(incident)-1, -1, -1):
            suffix[i] = suffix[i+1]+contributions[i]
        for i, (v, _) in enumerate(incident):
            if parent.get(v) == u:
                values[u, v] = prefix[i]+suffix[i+1]
    return values


def prepare(edges, weights=None):
    adjacency, parent, order = validate_tree(edges)
    leaves = {v for v in adjacency if len(adjacency[v]) == 1}
    weights = dict(weights) if weights is not None else {v: 1.0 for v in leaves}
    if set(weights) != leaves or any(not math.isfinite(w) or w <= 0 for w in weights.values()):
        raise ValueError('the prototype requires positive mass on every reference leaf')
    alpha = directed_sums(adjacency, parent, order, weights, True)
    masses = directed_sums(adjacency, parent, order, weights, False)
    return adjacency, parent, order, weights, alpha, masses


def certify_correlations(edges, correlations, eta=0.0, weights=None):
    """eta bounds each normalized directional correlation error simultaneously.

    With eta=0 and exact CFN moments this is the population algorithm.
    Floating arithmetic is not an outward-rounded numerical proof certificate.
    """
    adjacency, parent, order, weights, alpha, masses = prepare(edges, weights)
    if set(correlations) != set(weights):
        raise ValueError('one query correlation is required for each reference leaf')
    if not math.isfinite(eta) or eta < 0:
        raise ValueError('eta must be a finite nonnegative number')
    sums = directed_sums(adjacency, parent, order,
                         {a: weights[a]*correlations[a] for a in weights}, False)
    records, accepted = [], []
    for u, v, length in edges:
        distances = []
        for key in [(u,v), (v,u)]:
            c = sums[key]/masses[key]
            a = alpha[key]/masses[key]
            low, high = c-eta, c+eta
            if low <= 0 or a <= 0 or not math.isfinite(a):
                distances = []
                break
            distances.append((-.5*math.log(high/a), -.5*math.log(low/a)))
        record = {'edge': [u,v], 'length': length, 'accepted': False}
        if distances:
            (ulo,uhi), (vlo,vhi) = distances
            lower, upper = (ulo-vhi+length)/2, (uhi-vlo+length)/2
            record.update(coordinate_interval=[lower,upper],
                          pendant_interval=[(ulo+vlo-length)/2,(uhi+vhi-length)/2])
            record['accepted'] = lower > 1e-12 and upper < length-1e-12
            if record['accepted']:
                accepted.append(record)
        else:
            record['reason'] = 'nonpositive correlation lower bound or calibration underflow'
        records.append(record)
    return {'status': 'certified' if len(accepted)==1 else 'abstain',
            'accepted': accepted, 'edges': records}


def from_sequences(data):
    edges, seqs, query = data['edges'], data['sequences'], data['query']
    m = len(query)
    if m == 0 or any(c not in '01' for c in query):
        raise ValueError('query must be a nonempty 0/1 sequence')
    if any(len(s)!=m or any(c not in '01' for c in s) for s in seqs.values()):
        raise ValueError('reference sequences must be aligned binary sequences of query length')
    delta = data.get('delta', .05)
    if not 0 < delta < 1:
        raise ValueError('delta must lie in (0,1)')
    correlations = {a: sum(1 if x==y else -1 for x,y in zip(s,query))/m for a,s in seqs.items()}
    # There are 2|E| directed averages, each in [-1,1]. A union bound does not
    # assume independence between features, distances, or candidate edges.
    eta = math.sqrt(2*math.log(4*len(edges)/delta)/m)
    result = certify_correlations(edges, correlations, eta, data.get('weights'))
    result.update(sites=m, delta=delta, correlation_radius=eta,
                  assumptions='fixed true CFN backbone and weights; independent identically distributed sites')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', help='JSON input file')
    args = parser.parse_args()
    with open(args.input) as f:
        result = from_sequences(json.load(f))
    print(json.dumps(result, indent=2, allow_nan=False))


if __name__ == '__main__':
    main()
