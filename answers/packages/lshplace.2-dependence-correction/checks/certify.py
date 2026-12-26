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
import operator
from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction
from functools import lru_cache
from collections import defaultdict


def validate_tree(edges):
    adjacency = defaultdict(list)
    if not edges:
        raise ValueError('at least one edge is required')
    for u, v, length in edges:
        if u is None or v is None or u == v or rational(length) <= 0:
            raise ValueError("Require distinct named vertices and positive lengths")
        if not 0 < float(length) < math.inf:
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


# Products along the backbone are positive. Lower and upper evaluations
# therefore use the same tree recurrence, rounded in opposite directions.
DOWN = Context(prec=38, rounding=ROUND_FLOOR, Emin=-5000, Emax=5000)
UP = Context(prec=38, rounding=ROUND_CEILING, Emin=-5000, Emax=5000)
NEAR = Context(prec=38, Emin=-5000, Emax=5000)


def rational(value):
    if isinstance(value, bool) or not isinstance(value, (int, float, Fraction, Decimal)):
        raise ValueError("Expected a finite real number")
    if isinstance(value, Decimal):
        if not value.is_finite() or not -5000 <= value.adjusted() <= 5000:
            raise ValueError("Decimal input outside the working range")
    if isinstance(value, float) and not math.isfinite(value):
        raise ValueError("Expected a finite real number")
    return Fraction(value)


def rounded(value, ctx):
    return ctx.divide(Decimal(value.numerator), Decimal(value.denominator))


def endpoint(value, upper):
    """Enclose a finite rational endpoint in the requested direction."""
    result = float(value)
    if (upper and result < value) or (not upper and result > value):
        result = math.nextafter(result, math.inf if upper else -math.inf)
    if not math.isfinite(result):
        raise OverflowError("No finite output enclosure")
    return result


@lru_cache(maxsize=4096)
def decay_bounds(length):
    x = -2*rational(length)
    lo = NEAR.next_minus(NEAR.exp(rounded(x, DOWN)))
    hi = NEAR.next_plus(NEAR.exp(rounded(x, UP)))
    return max(Decimal(0), lo), hi


def directed_sums(adjacency, parent, order, node_values, ctx=None):
    """Compute component sums for the u side of each deleted edge (u,v)."""
    values = {}
    if ctx is None:
        zero = Fraction(0)
        add = operator.add

        def extend(length, value):
            return value
    else:
        zero = Decimal(0)
        add = ctx.add

        def extend(length, value):
            return ctx.multiply(decay_bounds(length)[ctx is UP], value)

    for u in reversed(order):
        p = parent[u]
        if p is not None:
            total = node_values.get(u, zero)
            for v, length in adjacency[u]:
                if v != p:
                    total = add(total, extend(length, values[v, u]))
            values[u, p] = total
    for u in order:
        incident = adjacency[u]
        terms = [extend(length, values[v, u]) for v, length in incident]
        prefix = [node_values.get(u, zero)]
        for term in terms:
            prefix.append(add(prefix[-1], term))
        suffix = zero
        for i in reversed(range(len(incident))):
            v = incident[i][0]
            if parent.get(v) == u:
                values[u, v] = add(prefix[i], suffix)
            suffix = add(suffix, terms[i])
    return values


def prepare(edges, weights=None):
    adjacency, parent, order = validate_tree(edges)
    leaves = {v for v in adjacency if len(adjacency[v]) == 1}
    weights = ({v: rational(w) for v, w in weights.items()} if weights is not None
               else dict.fromkeys(leaves, Fraction(1)))
    if set(weights) != leaves or any(w <= 0 for w in weights.values()):
        raise ValueError("Expected positive mass on every reference leaf")
    masses = directed_sums(adjacency, parent, order, weights)

    def calibration(ctx):
        rounded_weights = {v: rounded(w, ctx) for v, w in weights.items()}
        return directed_sums(adjacency, parent, order, rounded_weights, ctx)

    return adjacency, parent, order, weights, calibration(DOWN), calibration(UP), masses


def distance_interval(total, error, alpha_lo, alpha_hi):
    if total <= error or alpha_lo <= 0:
        return None
    lo = DOWN.divide(rounded(total-error, DOWN), alpha_hi)
    hi = UP.divide(rounded(total+error, UP), alpha_lo)
    if lo <= 0:
        return None
    # The negative factor reverses the endpoints.
    return (-Fraction(NEAR.next_plus(NEAR.ln(hi)))/2,
            -Fraction(NEAR.next_minus(NEAR.ln(lo)))/2)


def certify_correlations(edges, correlations, eta=0, weights=None):
    """Require simultaneous radius eta on normalized directional averages."""
    eta = rational(eta)
    if eta < 0:
        raise ValueError("The correlation radius must be nonnegative")
    adjacency, parent, order, weights, alpha_lo, alpha_hi, masses = prepare(edges, weights)
    if set(correlations) != set(weights):
        raise ValueError("Expected one query correlation for every reference leaf")
    sums = directed_sums(adjacency, parent, order,
                         {a: weights[a]*rational(correlations[a]) for a in weights})
    records, accepted = [], []
    for u, v, raw_length in edges:
        length = rational(raw_length)
        record = {"edge": [u,v], "length": float(length), "accepted": False}
        records.append(record)
        try:
            bounds = [distance_interval(sums[k], eta*masses[k], alpha_lo[k], alpha_hi[k])
                      for k in [(u,v), (v,u)]]
            if None in bounds:
                record["reason"] = "nonpositive correlation or calibration lower bound"
                continue
            (ulo, uhi), (vlo, vhi) = bounds
            lower = endpoint((ulo-vhi+length)/2, False)
            upper = endpoint((uhi-vlo+length)/2, True)
            record.update(coordinate_interval=[lower, upper],
                          pendant_interval=[endpoint((ulo+vlo-length)/2, False),
                                            endpoint((uhi+vhi-length)/2, True)])
            record["accepted"] = 0 < lower <= upper < min(length, float(length))
            if record["accepted"]:
                accepted.append(record)
        except ArithmeticError:
            record["reason"] = "numeric range exceeded"
    return {"status": "certified" if len(accepted) == 1 else "abstain",
            "accepted": accepted, "edges": records}


def from_sequences(data):
    edges, seqs, query = data["edges"], data["sequences"], data["query"]
    if not isinstance(query, str) or not query or set(query) - set("01"):
        raise ValueError("Query must be a nonempty binary sequence")
    m = len(query)
    if any(not isinstance(s,str) or len(s) != m or set(s)-set("01") for s in seqs.values()):
        raise ValueError("Expected aligned binary sequences of query length")
    delta = rational(data.get("delta", Fraction(1,20)))
    if not edges or not 0 < delta < 1:
        raise ValueError("Require a nonempty tree and delta in (0,1)")
    correlations = {a: Fraction(sum(1 if x==y else -1 for x,y in zip(s,query)), m)
                    for a,s in seqs.items()}
    # Bound all directed features using the same confidence budget.
    log_upper = NEAR.next_plus(NEAR.ln(rounded(4*len(edges)/delta, UP)))
    radius_squared = Fraction(log_upper)*2/m
    eta = NEAR.next_plus(NEAR.sqrt(rounded(radius_squared, UP)))
    result = certify_correlations(edges, correlations, eta, data.get("weights"))
    result.update(sites=m, delta=endpoint(delta, True), delta_exact=str(delta), correlation_radius=endpoint(Fraction(eta), True),
                  assumptions="fixed true CFN backbone and weights with iid sites")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', help='JSON input file')
    args = parser.parse_args()
    with open(args.input) as f:
        result = from_sequences(json.load(f, parse_float=Decimal))
    print(json.dumps(result, indent=2, allow_nan=False))


if __name__ == '__main__':
    main()
