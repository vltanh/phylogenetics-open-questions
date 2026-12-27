#!/usr/bin/env python3
"""Exact rational shared-anchor consistency with implicit repeated rounds.

The target is ProbCons' normalized transform with identity self-blocks, BEFORE
its support masks and numerical thresholding. The demo pair-HMM is replaceable;
this is not a parameter-for-parameter reimplementation of the ProbCons binary.
Only pairs incident to sampled sequence anchors are requested.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as Q
import argparse
import json
import math
import random


def require(ok, message):
    if not ok:
        raise ValueError(message)


@dataclass(frozen=True)
class Matrix:
    rows: int
    cols: int
    data: tuple[tuple[Q, ...], ...]

    @classmethod
    def make(cls, rows, cols, f):
        return cls(rows, cols, tuple(tuple(Q(f(i, j)) for j in range(cols)) for i in range(rows)))

    @classmethod
    def zero(cls, rows, cols):
        return cls.make(rows, cols, lambda i, j: 0)

    @classmethod
    def eye(cls, n):
        return cls.make(n, n, lambda i, j: int(i == j))

    def __getitem__(self, ij):
        i, j = ij
        return self.data[i][j]

    def __add__(self, other):
        require((self.rows, self.cols) == (other.rows, other.cols), "Matrix sum shape mismatch")
        return self.make(self.rows, self.cols, lambda i, j: self[i, j]+other[i, j])

    def __neg__(self):
        return self.scale(-1)

    def __sub__(self, other):
        return self + (-other)

    def scale(self, c):
        c = Q(c)
        return self.make(self.rows, self.cols, lambda i, j: c*self[i, j])

    def __matmul__(self, other):
        require(self.cols == other.rows, "Matrix product shape mismatch")
        return self.make(self.rows, other.cols,
                         lambda i, j: sum((self[i, r]*other[r, j] for r in range(self.cols)), Q(0)))

    @property
    def T(self):
        return self.make(self.cols, self.rows, lambda i, j: self[j, i])

    def hcat(self, other):
        require(self.rows == other.rows, "Horizontal block shape mismatch")
        return self.make(self.rows, self.cols+other.cols,
                         lambda i, j: self[i, j] if j < self.cols else other[i, j-self.cols])

    def vcat(self, other):
        require(self.cols == other.cols, "Vertical block shape mismatch")
        return self.make(self.rows+other.rows, self.cols,
                         lambda i, j: self[i, j] if i < self.rows else other[i-self.rows, j])

    def as_strings(self):
        return [[str(x) for x in row] for row in self.data]


def matrix_sum(matrices, rows, cols):
    out = Matrix.zero(rows, cols)
    for m in matrices:
        out = out+m
    return out


class PairHMM:
    """A proper symmetric three-state finite-emission pair HMM on alphabet A/B.

    M consumes one letter of each input; X and Y consume one letter in the
    corresponding input. No X/Y switch is allowed. Every state terminates with
    probability1/5; other outgoing probabilities sum to4/5. Initial termination
    has probability1/10 and the three initial-state masses sum to9/10.
    Conditioning on the two observed finite strings gives finite path posteriors.
    """
    initial = (Q(27, 50), Q(9, 50), Q(9, 50))
    transition = ((Q(3, 5), Q(1, 10), Q(1, 10)),
                  (Q(1, 5), Q(3, 5), Q(0)),
                  (Q(1, 5), Q(0), Q(3, 5)))
    terminal = (Q(1, 5),)*3
    consume = ((1, 1), (1, 0), (0, 1))

    def emission(self, state, x, y, i, j):
        if state == 0:
            return Q(3, 8) if x[i-1] == y[j-1] else Q(1, 8)
        return Q(1, 2)

    def posterior(self, x, y):
        require(set(x+y) <= {"A", "B"}, "The demo pair-HMM accepts only A/B letters")
        n, m = len(x), len(y)
        if not n or not m:
            return Matrix.zero(n, m)
        forward = [[[Q(0)]*3 for _ in range(m+1)] for _ in range(n+1)]
        for i in range(n+1):
            for j in range(m+1):
                for s, (di, dj) in enumerate(self.consume):
                    if i < di or j < dj:
                        continue
                    a, b = i-di, j-dj
                    incoming = self.initial[s] if (a, b) == (0, 0) else sum(
                        (forward[a][b][q]*self.transition[q][s] for q in range(3)), Q(0))
                    forward[i][j][s] = incoming*self.emission(s, x, y, i, j)
        backward = [[[Q(0)]*3 for _ in range(m+1)] for _ in range(n+1)]
        for i in range(n, -1, -1):
            for j in range(m, -1, -1):
                for s in range(3):
                    if (i, j) == (n, m):
                        backward[i][j][s] = self.terminal[s]
                        continue
                    total = Q(0)
                    for q, (di, dj) in enumerate(self.consume):
                        a, b = i+di, j+dj
                        if a <= n and b <= m:
                            total += self.transition[s][q]*self.emission(q, x, y, a, b)*backward[a][b][q]
                    backward[i][j][s] = total
        normalizer = sum((forward[n][m][s]*self.terminal[s] for s in range(3)), Q(0))
        require(normalizer > 0, "The observed pair has zero model probability")
        return Matrix.make(n, m, lambda i, j: forward[i+1][j+1][0]*backward[i+1][j+1][0]/normalizer)


class PosteriorOracle:
    """Lazy cache: self comparisons are identity; opposite orientations transpose."""
    def __init__(self, sequences, model=None):
        self.sequences = tuple(sequences)
        self.lengths = tuple(map(len, sequences))
        self.model = model or PairHMM()
        self.cache = {}

    def get(self, i, j):
        if i == j:
            return Matrix.eye(self.lengths[i])
        if i > j:
            return self.get(j, i).T
        if (i, j) not in self.cache:
            self.cache[i, j] = self.model.posterior(self.sequences[i], self.sequences[j])
        return self.cache[i, j]


@dataclass
class ImplicitConsistency:
    U: list[Matrix]
    H: Matrix
    D: list[Matrix]
    rounds: int

    @classmethod
    def from_anchors(cls, oracle, anchors):
        n = len(oracle.sequences)
        require(n > 0 and len(anchors) > 0, "At least one sequence and one anchor are required")
        require(all(type(z) is int and 0 <= z < n for z in anchors), "Invalid anchor index")
        width = sum(oracle.lengths[z] for z in anchors)
        U = []
        for i, length in enumerate(oracle.lengths):
            row = Matrix.zero(length, 0)
            for z in anchors:
                row = row.hcat(oracle.get(i, z))
            U.append(row)
        H = Matrix.eye(width).scale(Q(1, len(anchors)))
        D = [Matrix.eye(u.rows)-(u@H@u.T) for u in U]
        return cls(U, H, D, 1)

    @property
    def width(self):
        return self.H.rows

    def block(self, i, j):
        result = self.U[i]@self.H@self.U[j].T
        return result+self.D[i] if i == j else result

    def next_round(self):
        """Exact identity-reset transformation of THIS approximate kernel."""
        n, r = len(self.U), self.width
        gram = matrix_sum((u.T@u for u in self.U), r, r)
        top = (self.H@gram@self.H).hcat(self.H)
        bottom = self.H.hcat(Matrix.zero(r, r))
        core = top.vcat(bottom).scale(Q(1, n))
        features = [u.hcat(d@u) for u, d in zip(self.U, self.D)]
        diagonal = [Matrix.eye(v.rows)-(v@core@v.T) for v in features]
        return ImplicitConsistency(features, core, diagonal, self.rounds+1)

    def column_features(self, column):
        """column is a list of (sequence index, residue index), one per row."""
        return tuple(sum((self.U[i][j, r] for i, j in column), Q(0)) for r in range(self.width))

    def cross_column_score(self, left, right):
        require(not ({i for i, _ in left} & {i for i, _ in right}), "Profiles must have disjoint row sets")
        x, y = self.column_features(left), self.column_features(right)
        return sum((x[a]*self.H[a, b]*y[b] for a in range(self.width) for b in range(self.width)), Q(0))

    def alignment_score(self, columns):
        """Complete unweighted SP score through feature sums, without pair blocks."""
        total = Q(0)
        for col in columns:
            v = self.column_features(col)
            square = sum((v[a]*self.H[a, b]*v[b] for a in range(self.width) for b in range(self.width)), Q(0))
            singles = sum((sum((self.U[i][j, a]*self.H[a, b]*self.U[i][j, b]
                                for a in range(self.width) for b in range(self.width)), Q(0))
                           for i, j in col), Q(0))
            total += (square-singles)/2
        return total


def merge_profiles(rep, left, right):
    """Exact zero-gap-cost profile DP on the approximate consistency scores."""
    n, m = len(left), len(right)
    # Feature aggregation replaces the cross product of profile row pairs.
    require({i for column in left for i, _ in column}.isdisjoint(
        i for column in right for i, _ in column), "Profiles must have disjoint row sets")
    lf = Matrix(n, rep.width, tuple(rep.column_features(column) for column in left))
    rf = Matrix(m, rep.width, tuple(rep.column_features(column) for column in right))
    scores = lf@rep.H@rf.T
    dp = [[Q(0)]*(m+1) for _ in range(n+1)]
    choice = [[None]*(m+1) for _ in range(n+1)]
    for i in range(n+1):
        for j in range(m+1):
            if i == j == 0:
                continue
            candidates = []
            if i and j:
                candidates.append((dp[i-1][j-1]+scores[i-1, j-1], "D"))
            if i:
                candidates.append((dp[i-1][j], "H"))
            if j:
                candidates.append((dp[i][j-1], "V"))
            value = max(v for v, _ in candidates)
            dp[i][j] = value
            choice[i][j] = next(step for v, step in candidates if v == value)
    columns, i, j = [], n, m
    while i or j:
        step = choice[i][j]
        if step == "D":
            columns.append(left[i-1]+right[j-1]); i -= 1; j -= 1
        elif step == "H":
            columns.append(left[i-1]); i -= 1
        else:
            columns.append(right[j-1]); j -= 1
    return list(reversed(columns))


def progressive(rep, lengths, tree=None):
    """A fixed supplied guide tree; default balanced input order needs no pair calls."""
    def balanced(indices):
        if len(indices) == 1:
            return indices[0]
        k = len(indices)//2
        return [balanced(indices[:k]), balanced(indices[k:])]
    require(len(lengths) > 0, "At least one sequence is required")
    tree = balanced(list(range(len(lengths)))) if tree is None else tree
    leaves = []
    def solve(node):
        if type(node) is int:
            require(0 <= node < len(lengths), "Invalid guide-tree leaf")
            leaves.append(node)
            return [[(node, j)] for j in range(lengths[node])]
        require(isinstance(node, list) and len(node) == 2, "A guide-tree node must have two children")
        return merge_profiles(rep, solve(node[0]), solve(node[1]))
    result = solve(tree)
    require(sorted(leaves) == list(range(len(lengths))), "Guide tree must contain each sequence exactly once")
    return result, tree


def render(columns, sequences):
    return ["".join(next((sequences[s][r] for s, r in col if s == i), "-") for col in columns)
            for i in range(len(sequences))]


def entry_error_bound(total_residues, samples, rounds, failure_probability):
    require(samples > 0 and rounds >= 1 and 0 < failure_probability < 1, "Invalid confidence parameters")
    if total_residues == 0:
        return 0.0
    # M² coordinates are a conservative union bound; symmetric off-diagonal count can be smaller.
    initial = math.sqrt(math.log(2*total_residues**2/failure_probability)/(2*samples))
    return min(1.0, 2**(rounds-1)*initial)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", help="JSON: sequences, optional anchors or samples/seed, rounds and guide_tree")
    args = parser.parse_args()
    data = json.load(open(args.input)) if args.input else {
        "sequences": ["ABA", "AAB", "BA", "ABB", "BAB", "AA"],
        "anchors": [0, 3], "rounds": 2}
    sequences = data["sequences"]
    require(len(sequences) > 0, "Empty sequence collection")
    supplied = "anchors" in data
    seeded = "seed" in data
    random_draws = not (supplied or seeded)
    if supplied:
        anchors = data["anchors"]
    else:
        rng = random.Random(data["seed"]) if seeded else random.SystemRandom()
        samples = data.get("samples", 4)
        require(type(samples) is int and samples > 0, "Positive sample count required")
        anchors = [rng.randrange(len(sequences)) for _ in range(samples)]
    rounds = data.get("rounds", 2)
    require(type(rounds) is int and rounds >= 1, "Positive number of consistency rounds required")
    oracle = PosteriorOracle(sequences)
    rep = ImplicitConsistency.from_anchors(oracle, anchors)
    for _ in range(rounds-1):
        rep = rep.next_round()
    calls_before_alignment = len(oracle.cache)
    columns, tree = progressive(rep, oracle.lengths, data.get("guide_tree"))
    assert len(oracle.cache) == calls_before_alignment
    delta = data.get("failure_probability", 0.05)
    report = {"target": "unmasked identity-reset ProbCons transformation",
              "arithmetic": "exact fractions.Fraction; confidence radius displayed as float",
              "sequences": sequences, "anchors": anchors, "sampled_uniformly": random_draws,
              "rounds": rounds, "feature_width": rep.width,
              "posterior_calls": len(oracle.cache), "all_pairs_calls": len(sequences)*(len(sequences)-1)//2,
              "queried_pairs": [list(p) for p in sorted(oracle.cache)],
              "dense_posterior_array_materialized": False,
              "guide_tree": tree, "alignment": render(columns, sequences),
              "approximate_SP_score": str(rep.alignment_score(columns)),
              "uniform_entry_error_radius": entry_error_bound(sum(oracle.lengths), len(anchors), rounds, delta)
                  if random_draws else None,
              "failure_probability": delta if random_draws else None,
              "confidence_model": "Independent uniform sequence draws" if random_draws else None,
              "scope": "A fixed-guide progressive heuristic, not a global MSA optimizer or reproduction of support masking."}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
