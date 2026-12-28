#!/usr/bin/env python3
"""Exact rational prototype for integer-time PAM alignment and tail certificates.

No floating-point arithmetic is used.  The paper permits real algebraic spectral
certificates; this small implementation deliberately accepts rational certificates.
It constructs the complete SP alignment DAG, including pairwise affine-gap state.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import lcm
import argparse
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rat(x):
    return x if isinstance(x, Q) else Q(str(x))


@dataclass(frozen=True)
class ExpPoly:
    terms: tuple[tuple[Q, Q], ...] = ()  # (base, coefficient), increasing bases

    @classmethod
    def make(cls, terms):
        acc = {}
        for b, c in terms:
            b, c = rat(b), rat(c)
            acc[b] = acc.get(b, Q(0)) + c
        return cls(tuple(sorted((b, c) for b, c in acc.items() if c)))

    @classmethod
    def constant(cls, c):
        return cls.make([(1, c)])

    def __add__(self, other):
        return self.make(self.terms + other.terms)

    def __neg__(self):
        return self.make((b, -c) for b, c in self.terms)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        return self.make((b*d, c*e) for b, c in self.terms for d, e in other.terms)

    def __pow__(self, n):
        if n < 0:
            raise ValueError("Only nonnegative integral exponents are supported")
        p, a = self.constant(1), self
        while n:
            if n & 1:
                p = p * a
            a, n = a * a, n // 2
        return p

    def eval(self, t):
        return sum((c * b**t for b, c in self.terms), Q(0))

    def subsequence(self, step, offset):
        if step < 1 or offset < 1:
            raise ValueError("Use positive step and offset; time zero is excluded")
        return self.make((b**step, c*b**offset) for b, c in self.terms)

    def leading_sign(self):
        if any(b <= 0 for b, _ in self.terms):
            raise ValueError("Asymptotic order requires strictly positive bases")
        return 0 if not self.terms else (1 if self.terms[-1][1] > 0 else -1)

    def tail_certificate(self):
        """Find N with C*q**N < |a|, after exact grouping/cancellation."""
        sign = self.leading_sign()
        if not sign:
            return {"sign": 0, "start": 0, "terms": []}
        root, lead = self.terms[-1]
        lower = self.terms[:-1]
        ratio = lower[-1][0] / root if lower else Q(0)
        mass = sum((abs(c) for _, c in lower), Q(0))
        start = 0
        while mass * ratio**start >= abs(lead):
            start = max(1, 2*start)
        cert = {"sign": sign, "start": start, "root": str(root),
                "lead": str(lead), "ratio": str(ratio), "mass": str(mass),
                "terms": [[str(b), str(c)] for b, c in self.terms]}
        assert check_tail(self, cert)
        return cert


def check_tail(poly, cert):
    if type(cert.get("start")) is not int or cert["start"] < 0:
        return False
    if not poly.terms:
        return cert["sign"] == 0 and cert["start"] == 0
    if any(b <= 0 for b, _ in poly.terms):
        return False
    root, lead = poly.terms[-1]
    low = poly.terms[:-1]
    q = rat(cert["ratio"])
    mass = sum((abs(c) for _, c in low), Q(0))
    return (cert["sign"] == (1 if lead > 0 else -1)
            and rat(cert["root"]) == root and rat(cert["lead"]) == lead
            and rat(cert["mass"]) == mass and 0 <= q < 1
            and all(b <= q*root for b, _ in low)
            and cert["start"] >= 0
            and mass*q**cert["start"] < abs(lead))


def matmul(a, b):
    return [[sum((a[i][k]*b[k][j] for k in range(len(b))), Q(0))
             for j in range(len(b[0]))] for i in range(len(a))]


def eye(d):
    return [[Q(i == j) for j in range(d)] for i in range(d)]


def matpow(a, n):
    out = eye(len(a))
    while n:
        if n & 1:
            out = matmul(out, a)
        a, n = matmul(a, a), n//2
    return out


class Model:
    def __init__(self, data):
        self.alphabet = data["alphabet"]
        self.d = len(self.alphabet)
        conv = lambda m: [[rat(v) for v in row] for row in m]
        self.P, self.U, self.V = (conv(data[x]) for x in ("P", "U", "V"))
        self.eigen = [rat(x) for x in data["eigenvalues"]]
        self.pi = [rat(x) for x in data["stationary"]]
        self.qopen, self.qextend = rat(data["gap_open_factor"]), rat(data["gap_extend_factor"])
        require(self.d > 0, "The alphabet must be nonempty")
        require(all(len(a) == self.d and all(len(r) == self.d for r in a)
                    for a in (self.P, self.U, self.V)), "Wrong matrix dimensions")
        require(len(self.pi) == len(self.eigen) == self.d, "Wrong spectral dimensions")
        require(len(set(self.alphabet)) == self.d, "Repeated alphabet entry")
        require(all(x > 0 for row in self.P for x in row), "P must be strictly positive")
        require(all(sum(row) == 1 for row in self.P), "P must be stochastic")
        require(all(x > 0 for x in self.pi) and sum(self.pi) == 1, "Invalid stationary vector")
        require(all(sum(self.pi[i]*self.P[i][j] for i in range(self.d)) == self.pi[j]
                    for j in range(self.d)), "The vector is not stationary")
        require(matmul(self.U, self.V) == matmul(self.V, self.U) == eye(self.d),
                "The claimed eigenvector matrices are not inverses")
        diagonal = [[self.eigen[i] if i == j else Q(0) for j in range(self.d)]
                    for i in range(self.d)]
        require(matmul(matmul(self.U, diagonal), self.V) == self.P,
                "The spectral certificate does not reconstruct P")
        require(self.qopen > 0 and self.qextend > 0, "Gap factors must be positive")
        self.table = [[ExpPoly.make((self.eigen[r], self.U[i][r]*self.V[r][j]/self.pi[j])
                                   for r in range(self.d))
                       for j in range(self.d)] for i in range(self.d)]
        self.reversible = all(self.pi[i]*self.P[i][j] == self.pi[j]*self.P[j][i]
                              for i in range(self.d) for j in range(self.d))


class AlignmentDAG:
    def __init__(self, model, strings, weights=None):
        self.model = model
        self.strings = strings
        self.k = len(strings)
        require(self.k >= 1, "At least one input sequence is required")
        self.seq = [tuple(model.alphabet.index(a) for a in s) for s in strings]
        self.lengths = tuple(map(len, self.seq))
        self.pairs = tuple(combinations(range(self.k), 2))
        weights = [Q(1)]*len(self.pairs) if weights is None else list(map(rat, weights))
        require(len(weights) == len(self.pairs) and all(w >= 0 for w in weights),
                "Provide one nonnegative rational weight per unordered row pair")
        self.denominator = lcm(*(w.denominator for w in weights)) if weights else 1
        self.weights = tuple(int(w*self.denominator) for w in weights)
        self.source = ((0,)*self.k, (0,)*len(self.pairs))

    @lru_cache(None)
    def edges(self, state):
        pos, previous = state
        if pos == self.lengths:
            return ()
        edges = []
        for mask in range(1, 1 << self.k):
            if any(mask >> i & 1 and pos[i] == self.lengths[i] for i in range(self.k)):
                continue
            letters = tuple(self.seq[i][pos[i]] if mask >> i & 1 else None
                            for i in range(self.k))
            after = tuple(pos[i] + (mask >> i & 1) for i in range(self.k))
            history = list(previous)
            weight = ExpPoly.constant(1)
            for p, (i, j) in enumerate(self.pairs):
                a, b = letters[i], letters[j]
                if a is None and b is None:
                    continue  # delete double-gap columns in the induced pairwise alignment
                kind = 1 if a is None else (2 if b is None else 0)
                if kind == 0:
                    factor = self.model.table[a][b]
                else:
                    q = self.model.qextend if previous[p] == kind else self.model.qopen
                    factor = ExpPoly.constant(q)
                history[p] = kind
                weight *= factor**self.weights[p]
            edges.append((mask, (after, tuple(history)), weight))
        return tuple(edges)

    def tail(self, step, offset):
        potentials, choices = {}, {}

        def solve(v):
            if v in potentials:
                return potentials[v]
            edges = self.edges(v)
            if not edges:
                assert v[0] == self.lengths
                best = ExpPoly.constant(1)
                choices[v] = ()
            else:
                candidates = [(mask, w.subsequence(step, offset)*solve(u))
                              for mask, u, w in edges]
                best = candidates[0][1]
                for _, c in candidates[1:]:
                    if (c-best).leading_sign() > 0:
                        best = c
                choices[v] = tuple(mask for mask, c in candidates if c == best)
            potentials[v] = best
            return best

        solve(self.source)
        start, margins = 0, []
        for v, f in potentials.items():
            for mask, u, w in self.edges(v):
                delta = f - w.subsequence(step, offset)*potentials[u]
                cert = delta.tail_certificate()
                assert cert["sign"] >= 0
                start = max(start, cert["start"])
                margins.append((v, mask, u, delta, cert))
        out = {"step": step, "offset": offset, "start": start,
               "potentials": potentials, "choices": choices, "margins": margins}
        assert self.check_local_certificate(out)
        return out

    def check_local_certificate(self, out):
        try:
            step, offset, start = (out[k] for k in ("step", "offset", "start"))
            if (type(step) is not int or type(offset) is not int or type(start) is not int
                    or step < 1 or offset < 1 or start < 0):
                return False
            f, choices = out["potentials"], out["choices"]
            todo, reachable = [self.source], set()
            expected_edges = {}
            while todo:
                v = todo.pop()
                if v in reachable:
                    continue
                reachable.add(v)
                for mask, u, w in self.edges(v):
                    expected_edges[v, mask, u] = w
                    todo.append(u)
            if set(f) != reachable or set(choices) != reachable:
                return False
            for v in reachable:
                edges = self.edges(v)
                if not edges:
                    if f[v] != ExpPoly.constant(1) or choices[v] != ():
                        return False
                else:
                    actual = tuple(mask for mask, u, w in edges
                                   if f[v] == w.subsequence(step, offset)*f[u])
                    if not actual or choices[v] != actual:
                        return False
            seen = set()
            for v, mask, u, delta, cert in out["margins"]:
                key = (v, mask, u)
                if key in seen or key not in expected_edges:
                    return False
                seen.add(key)
                w = expected_edges[key]
                if delta != f[v]-w.subsequence(step, offset)*f[u]:
                    return False
                if not check_tail(delta, cert) or cert["sign"] < 0 or cert["start"] > start:
                    return False
            return seen == set(expected_edges)
        except (KeyError, TypeError, ValueError, ZeroDivisionError, IndexError, AttributeError, OverflowError):
            return False

    def exact(self, t):
        if t < 1:
            raise ValueError("The model is scored at integer times t >= 1")
        choices = {}

        @lru_cache(None)
        def solve(v):
            edges = self.edges(v)
            if not edges:
                choices[v] = ()
                return Q(1)
            values = [(m, w.eval(t)*solve(u)) for m, u, w in edges]
            assert all(w.eval(t) > 0 for _, _, w in edges)
            best = max(c for _, c in values)
            choices[v] = tuple(m for m, c in values if c == best)
            return best

        value = solve(self.source)
        return value, choices

    def one_alignment(self, choices):
        v, columns = self.source, []
        while self.edges(v):
            mask = choices[v][0]
            columns.append(tuple(self.strings[i][v[0][i]] if mask >> i & 1 else "-"
                                 for i in range(self.k)))
            v = next(u for m, u, _ in self.edges(v) if m == mask)
        return ["".join(c[i] for c in columns) for i in range(self.k)]


def sample_model(eigen="-1/2"):
    z = rat(eigen)
    return {"alphabet": ["A", "B"],
            "P": [[str((1+z)/2), str((1-z)/2)], [str((1-z)/2), str((1+z)/2)]],
            "U": [[1, 1], [1, -1]], "V": [["1/2", "1/2"], ["1/2", "-1/2"]],
            "eigenvalues": [1, str(z)], "stationary": ["1/2", "1/2"],
            "gap_open_factor": "1/2", "gap_extend_factor": "1/2"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", help="JSON with model, sequences, optional pair_weights")
    parser.add_argument("--times", type=int, default=6,
                        help="Minimum displayed time horizon; the entire uncertified prefix is always included")
    args = parser.parse_args()
    data = json.load(open(args.input)) if args.input else {"model": sample_model(), "sequences": ["A", "AB"]}
    dag = AlignmentDAG(Model(data["model"]), data["sequences"], data.get("pair_weights"))
    tails = [dag.tail(2, p) for p in (1, 2)]
    cutoff = 2*max(x["start"] for x in tails)+2
    def graph(choices):
        return [{"positions": list(v[0]), "pair_gap_states": list(v[1]),
                 "optimal_column_masks": list(ms)} for v, ms in sorted(choices.items())]
    report = {"complete_prefix_through": max(args.times, cutoff),
              "sequences": dag.strings, "common_weight_denominator": dag.denominator,
              "model_reversible": dag.model.reversible,
              "tails": [{"step": x["step"], "offset": x["offset"],
                         "start_index": x["start"], "first_certified_time": 2*x["start"]+x["offset"],
                         "vertices": len(x["potentials"]), "edge_certificates": len(x["margins"]),
                         "one_tail_alignment": dag.one_alignment(x["choices"]),
                         "optimal_edge_graph": graph(x["choices"])} for x in tails],
              "prefix": []}
    for t in range(1, max(args.times, cutoff)+1):
        val, choices = dag.exact(t)
        report["prefix"].append({"time": t, "product_score": str(val),
                                 "one_optimum": dag.one_alignment(choices),
                                 "optimal_edge_graph": graph(choices)})
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
