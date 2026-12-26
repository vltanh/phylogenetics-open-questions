"""Exact finite entropy identities, using rational combinations of logs of primes."""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod


@cache
def factors(n):
    out = defaultdict(int)
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] += 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        out[n] += 1
    return dict(out)


def log_sum(terms):
    out = defaultdict(F)
    for coefficient, x in terms:
        if coefficient:
            assert x > 0
            for p, count in factors(x.numerator).items():
                out[p] += coefficient * count
            for p, count in factors(x.denominator).items():
                out[p] -= coefficient * count
    return {p: c for p, c in out.items() if c}


def combine(*terms):
    out = defaultdict(F)
    for coefficient, expr in terms:
        for p, value in expr.items():
            out[p] += coefficient * value
    return {p: c for p, c in out.items() if c}


def entropy(law):
    assert sum(law.values()) == 1
    return log_sum((-w, w) for w in law.values())


class Broadcast:
    def __init__(self, prior, transitions):
        self.prior = prior
        self.transitions = transitions
        self.colors = range(len(prior))
        assert sum(prior) == 1
        assert all(sum(row) == 1 for row in transitions)
        for a, b in product(self.colors, repeat=2):
            assert prior[a] * transitions[a][b] == prior[b] * transitions[b][a]

    @cache
    def layer(self, k, n, a):
        if n == 0:
            return {a: F(1)}
        return self.star_given(k, a, tuple(self.layer(k, n - 1, x) for x in self.colors))

    def star_given(self, arity, a, signal):
        branch = defaultdict(F)
        for x in self.colors:
            for y, p in signal[x].items():
                branch[y] += self.transitions[a][x] * p
        return {w: prod(branch[b] for b in w) for w in product(branch, repeat=arity)}

    def k_star(self, arity, signal):
        out = defaultdict(F)
        for x in self.colors:
            for b, p in self.star_given(arity, x, signal).items():
                out[b] += self.prior[x] * p
        return out

    def edge(self, left, right):
        out = defaultdict(F)
        for a, b in product(self.colors, repeat=2):
            weight = self.prior[a] * self.transitions[a][b]
            for u, p in left[a].items():
                for v, q in right[b].items():
                    out[u, v] += weight * p * q
        return out

    def signal_mass(self, signal):
        out = defaultdict(F)
        for a in self.colors:
            for b, p in signal[a].items():
                out[b] += self.prior[a] * p
        return out

    def posterior_signal(self, signal):
        marginal = self.signal_mass(signal)
        values = {
            b: tuple(self.prior[a] * signal[a].get(b, 0) / weight for a in self.colors)
            for b, weight in marginal.items() if weight > 0
        }
        out = defaultdict(F)
        for b, eta in values.items():
            out[eta] += marginal[b]
        return out

    def complexity(self, d, posterior_law):
        entries = [(eta, p) for eta, p in posterior_law.items() if p]
        edge_terms = []
        for (eta, p), (zeta, q) in product(entries, repeat=2):
            ratio = sum(
                self.transitions[a][b] * eta[a] * zeta[b] / self.prior[b]
                for a, b in product(self.colors, repeat=2)
            )
            edge_terms.append((F(d, 2) * p * q * ratio, ratio))
        star_terms = []
        for signals in product(entries, repeat=d):
            ratio = sum(
                self.prior[a] * prod(
                    sum(self.transitions[a][b] * eta[b] / self.prior[b] for b in self.colors)
                    for eta, _ in signals
                )
                for a in self.colors
            )
            star_terms.append((-prod(p for _, p in signals) * ratio, ratio))
        return log_sum(edge_terms + star_terms)


def check_boundaries(tree):
    k = 2
    d = k + 1
    for n in range(3):
        branches = tuple(tree.layer(k, n, x) for x in tree.colors)
        following = tuple(tree.layer(k, n + 1, x) for x in tree.colors)
        f = entropy(tree.signal_mass(branches))
        next_f = entropy(tree.signal_mass(following))
        edge = entropy(tree.edge(branches, branches))
        cross_edge = entropy(tree.edge(branches, following))
        star = entropy(tree.k_star(d, branches))
        sigma = tree.complexity(d, tree.posterior_signal(branches))
        assert sigma == combine((1, star), (-F(d, 2), edge))
        information = combine((2, f), (-1, edge))
        cross_information = combine((1, f), (1, next_f), (-1, cross_edge))
        assert sigma == combine(
            (1, next_f), (-k, f), (F(d, 2), information), (-1, cross_information),
        )


def check_bethe(tree, d, signal):
    vertex = tree.k_star(d, signal)
    joint_star = {
        (a, b): tree.prior[a] * w
        for a in tree.colors
        for b, w in tree.star_given(d, a, signal).items()
    }
    joint_edge = {
        (a, b, u, v): tree.prior[a] * tree.transitions[a][b] * p * q
        for a, b in product(tree.colors, repeat=2)
        for u, p in signal[a].items()
        for v, q in signal[b].items()
    }
    vertex_cond = combine((1, entropy(joint_star)), (-1, entropy(vertex)))
    edge_cond = combine((1, entropy(joint_edge)), (-1, entropy(tree.edge(signal, signal))))
    prior = entropy(dict(enumerate(tree.prior)))
    pair = entropy({
        (a, b): tree.prior[a] * tree.transitions[a][b]
        for a, b in product(tree.colors, repeat=2)
    })
    sigma = tree.complexity(d, tree.posterior_signal(signal))
    assert sigma == combine((F(d, 2), pair), (1 - d, prior),
                            (-F(d, 2), edge_cond), (d - 1, vertex_cond))


def main():
    biased = Broadcast((F(1, 3), F(2, 3)), ((F(1, 2), F(1, 2)), (F(1, 4), F(3, 4))))
    check_boundaries(biased)
    check_bethe(biased, 3, ({"constant": F(1)}, {"constant": F(1)}))
    states = range(4)
    blocks = Broadcast((F(1, 4),) * 4, tuple(
        tuple(F(1, 2) if a // 2 == b // 2 else F(0) for b in states) for a in states
    ))
    check_bethe(blocks, 4, tuple({a // 2: F(1)} for a in states))
    print("Checked exact sphere and depth-refinement identities at depths 0–2")
    print("Checked the Bethe identity on uninformative and nontrivial fixed points")


if __name__ == "__main__":
    main()
