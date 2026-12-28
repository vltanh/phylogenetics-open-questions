#!/usr/bin/env python3
"""Exact FP/ES coincidence recognition and positive ranking witnesses.

Python standard library only. Rational numbers are integers or strings (e.g. "3/7").
Input JSON: {"taxa": ["a", "b"], "clusters": [["a"], ["b"], ["a", "b"]],
             "weights": ["1", "2", "3"]}.  Weights are optional and default to one.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
from positive_flow import positive_coincidence, rank_three_balance


class Model:
    def __init__(self, taxa, clusters):
        self.taxa = tuple(taxa)
        if not self.taxa or len(set(self.taxa)) != len(self.taxa):
            raise ValueError("taxa must be a nonempty list of distinct labels")
        if any(not isinstance(x, str) for x in self.taxa):
            raise ValueError("taxon labels must be strings")
        supplied = [frozenset(c) for c in clusters]
        if any(len(c) != len(original) for c, original in zip(supplied, clusters)):
            raise ValueError("a cluster contains repeated taxon labels")
        if len(set(supplied)) != len(supplied):
            raise ValueError("clusters must be distinct")
        if any(not c or not c <= set(self.taxa) for c in supplied):
            raise ValueError("clusters must be nonempty subsets of taxa")
        self.input_clusters = tuple(supplied)
        self.clusters = tuple(sorted(supplied, key=lambda c: (len(c), tuple(sorted(c)))))
        self.children = {}
        self.clean = {}
        self.arity = {}
        for c in self.clusters:
            candidates = [d for d in self.clusters if d < c]
            self.children[c] = tuple(d for d in candidates
                                     if not any(d < e for e in candidates))
            covered = frozenset().union(*self.children[c])
            self.clean[c] = c - covered
            self.arity[c] = len(self.children[c]) + len(self.clean[c])
            assert self.arity[c] > 0
        self.fp_rows = {c: {x: Q(1, len(c)) if x in c else Q(0) for x in self.taxa}
                        for c in self.clusters}
        self.es_rows = None

    def local_residual(self, c):
        """The condition uses only maximal children, their sizes, and membership."""
        return {x: Q(x in self.clean[c]) + sum(
                    (self.fp_rows[d][x] for d in self.children[c]), Q(0))
                   - self.arity[c] * self.fp_rows[c][x]
                for x in self.taxa}

    def first_failure(self):
        for c in self.clusters:
            residual = self.local_residual(c)
            if any(residual.values()):
                return c, residual
        return None

    def equal_splits(self):
        if self.es_rows is None:
            rows = {}
            for c in self.clusters:
                rows[c] = {x: (Q(x in self.clean[c]) + sum(
                           (rows[d][x] for d in self.children[c]), Q(0))) / self.arity[c]
                           for x in self.taxa}
            self.es_rows = rows
        return self.es_rows

    def scores(self, w):
        es = self.equal_splits()
        p = {x: sum((w[c] * self.fp_rows[c][x] for c in self.clusters), Q(0))
             for x in self.taxa}
        e = {x: sum((w[c] * es[c][x] for c in self.clusters), Q(0))
             for x in self.taxa}
        return p, e

    def positive_score_witness(self):
        failed = self.first_failure()
        if failed is None:
            return None
        w = dict.fromkeys(self.clusters, Q(1))
        p, e = self.scores(w)
        if p == e:
            # The first failed cluster has smaller, uniform ES children.
            w[failed[0]] += 1
            p, e = self.scores(w)
        assert p != e and all(value > 0 for value in w.values())
        return w, p, e

    def positive_ranking_witness(self):
        if any(frozenset([x]) not in self.fp_rows for x in self.taxa):
            raise ValueError("the ranking theorem requires every singleton cluster")
        witness = self.positive_score_witness()
        if witness is None:
            return None
        w, p, e = witness
        d = {x: e[x] - p[x] for x in self.taxa}
        k = 1 + sum((abs(p[x] + d[x] / 2) for x in self.taxa), Q(0))
        for x in self.taxa:
            a = k - p[x] - d[x] / 2
            assert a > 0
            w[frozenset([x])] += a
        x = max(self.taxa, key=d.__getitem__)
        y = min(self.taxa, key=d.__getitem__)
        p, e = self.scores(w)
        assert p[x] < p[y] and e[y] < e[x]
        assert all(v > 0 for v in w.values())
        return w, x, y, p, e


def rational(value):
    if isinstance(value, bool) or not isinstance(value, (int, str)):
        raise ValueError("weights must be integers or rational strings; floating point is not accepted")
    return Q(value)


def analyze(data):
    model = Model(data["taxa"], data["clusters"])
    weights = data.get("weights", [1] * len(model.input_clusters))
    if len(weights) != len(model.input_clusters):
        raise ValueError("weights must have the same length as clusters")
    w = {c: rational(v) for c, v in zip(model.input_clusters, weights)}
    p, e = model.scores(w)
    failed = model.first_failure()
    out = {"balanced": failed is None,
           "all_positive_weight_scores_equal": failed is None,
           "input_weight_scores_equal": p == e,
           "FP": {x: str(p[x]) for x in model.taxa},
           "ES": {x: str(e[x]) for x in model.taxa}}
    out["positive_coincidence"] = positive_coincidence(model)
    out["rank_three_balance"] = rank_three_balance(model, w)
    if failed:
        c, residual = failed
        out["minimal_local_failure"] = {
            "cluster": sorted(c), "children": [sorted(d) for d in model.children[c]],
            "clean": sorted(model.clean[c]), "arity": model.arity[c],
            "residual": {x: str(residual[x]) for x in model.taxa}}
        if all(frozenset([x]) in model.fp_rows for x in model.taxa):
            v, x, y, p, e = model.positive_ranking_witness()
            out["strict_reversal"] = {"pair": [x, y],
                "clusters": [sorted(c) for c in model.clusters],
                "positive_weights": [str(v[c]) for c in model.clusters],
                "FP": {x: str(p[x]) for x in model.taxa},
                "ES": {x: str(e[x]) for x in model.taxa}}
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    print(json.dumps(analyze(json.loads(args.input.read_text())), indent=2))


if __name__ == "__main__":
    main()
