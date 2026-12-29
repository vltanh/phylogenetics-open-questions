#!/usr/bin/env python3
"""Exact reconstruction and a complete family of equal-input linear invariants.

This is a rational reference implementation, not Lean-extracted software.
For k states it accepts exactly k+1 leaves and positive nonuniform frequencies.
Passing the residual test certifies membership in the LINEAR SPAN, not in the
convex hull of stochastic mixtures and not in a particular tree model.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path


def partitions(n):
    """Restricted-growth strings, ordered from finer to coarser."""
    def visit(prefix):
        if len(prefix) == n:
            yield tuple(prefix)
        else:
            for block in range(max(prefix, default=-1) + 2):
                yield from visit(prefix + [block])
    return sorted(visit([]), key=lambda p: (-len(set(p)), p))


def refines(fine, coarse):
    return all(fine[i] != fine[j] or coarse[i] == coarse[j]
               for i in range(len(fine)) for j in range(i))


def cluster(pi, partition, pattern):
    """The actual independent coloring probability for partition blocks."""
    answer = F(1)
    for block in range(max(partition) + 1):
        states = {pattern[i] for i, b in enumerate(partition) if b == block}
        if len(states) != 1:
            return F(0)
        answer *= pi[states.pop()]
    return answer


def add_scaled(target, source, scale):
    for key, value in source.items():
        target[key] = target.get(key, F(0)) + scale * value
        if target[key] == 0:
            del target[key]


class Chart:
    def __init__(self, pi):
        self.pi = tuple(map(F, pi))
        self.k = len(self.pi)
        self.n = self.k + 1
        if self.k < 2 or any(p <= 0 for p in self.pi) or sum(self.pi) != 1:
            raise ValueError("pi must contain at least two positive frequencies summing to one")
        self.a, self.b = next(((a, b) for a in range(self.k) for b in range(a + 1, self.k)
                               if self.pi[a] != self.pi[b]), (None, None))
        if self.a is None:
            raise ValueError("uniform frequencies use the separate, previously known uniform theory")
        self.parts = partitions(self.n)
        self.discrete = tuple(range(self.n))
        self.characters = list(product(range(self.k), repeat=self.n))
        self.first = (self.a,) + tuple(range(self.k))
        self.second = tuple(self.b if s == self.a else self.a if s == self.b else s
                            for s in self.first)
        self.denom = (self.pi[self.a] - self.pi[self.b])
        for p in self.pi:
            self.denom *= p
        self.forms = {self.discrete: {self.first: 1 / self.denom,
                                     self.second: -1 / self.denom}}
        for p in self.parts[1:]:
            # A restricted-growth string with <=k blocks is an actual character.
            chi = p
            diagonal = cluster(self.pi, p, chi)
            row = {chi: 1 / diagonal}
            for q in self.parts:
                if q == p:
                    break
                value = cluster(self.pi, q, chi)
                if value:
                    add_scaled(row, self.forms[q], -value / diagonal)
            self.forms[p] = row

    @staticmethod
    def evaluate(form, values):
        return sum((coefficient * values[character] for character, coefficient in form.items()), F(0))

    def recover(self, values):
        return {p: self.evaluate(self.forms[p], values) for p in self.parts}

    def assemble(self, coefficients):
        return {chi: sum((coefficients.get(p, F(0)) * cluster(self.pi, p, chi)
                          for p in self.parts), F(0)) for chi in self.characters}

    def residual_form(self, chi):
        row = {chi: F(1)}
        for p in self.parts:
            value = cluster(self.pi, p, chi)
            if value:
                add_scaled(row, self.forms[p], -value)
        return row

    def residuals(self, values):
        recovered = self.assemble(self.recover(values))
        return {chi: values[chi] - recovered[chi] for chi in self.characters}

    def certificate(self, values):
        coefficients = self.recover(values)
        residuals = self.residuals(values)
        nonzero = [(chi, value) for chi, value in residuals.items() if value]
        return {
            "states": self.k,
            "leaves": self.n,
            "frequencies": list(map(str, self.pi)),
            "contrast_states": [self.a, self.b],
            "contrast_denominator": str(self.denom),
            "partition_count": len(self.parts),
            "linear_span_member": not nonzero,
            "interpretation": "Zero residual certifies the linear span only, not a stochastic mixture decomposition.",
            "coefficients": [{"partition": p, "coefficient": str(coefficients[p])} for p in self.parts],
            "nonzero_residuals": [{"pattern": chi, "value": str(value)} for chi, value in nonzero],
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON: pi, and values in lexicographic pattern order")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--equations", type=Path, help="also write nonzero sparse residual equations")
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    chart = Chart(data["pi"])
    if len(data["values"]) != len(chart.characters):
        raise ValueError(f"expected {len(chart.characters)} pattern values")
    values = dict(zip(chart.characters, map(F, data["values"])))
    answer = chart.certificate(values)
    encoded = json.dumps(answer, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded)
    else:
        print(encoded, end="")
    if args.equations:
        equations = []
        for chi in chart.characters:
            form = chart.residual_form(chi)
            if form:
                equations.append({"pattern": chi, "terms": [
                    {"coordinate": coordinate, "coefficient": str(coefficient)}
                    for coordinate, coefficient in sorted(form.items())]})
        args.equations.write_text(json.dumps({"equations": equations,
            "note": "Complete, generally redundant family of homogeneous linear model equations."}, indent=2) + "\n")


if __name__ == "__main__":
    main()
