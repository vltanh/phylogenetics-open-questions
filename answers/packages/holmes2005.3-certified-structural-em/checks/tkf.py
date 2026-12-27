"""TKF91 endpoint kernels and finite-state tree marginalization."""
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod


def endpoint_kernel(alpha, beta, zero, composition, substitution):
    """Exact geometric-link forward calculation for two unaligned words."""
    @cache
    def kernel(source, target):
        row = [1 - beta]
        for letter in target:
            row.append(row[-1] * beta * composition[letter])
        for letter in source:
            next_row = [zero * row[0]]
            continued = 0
            for j, emitted in enumerate(target):
                emitted_again = composition[emitted]
                first = alpha * substitution[letter, emitted] + (1 - alpha - zero) * emitted_again
                continued = beta * emitted_again * continued + row[j] * first
                next_row.append(zero * row[j + 1] + (1 - beta) * continued)
            row = next_row
        return row[-1]
    return kernel


def edge_parameters(ratio, base):
    """Choose a rational base for which both required decay powers are rational."""
    power = 1 / (1 - ratio)
    decay = base**power.denominator
    alpha = base**power.numerator
    zero = (1 - decay) / (1 - ratio * decay)
    return alpha, ratio * zero, zero, decay


def space(alphabet, cutoff):
    return tuple(''.join(word) for n in range(cutoff + 1) for word in product(alphabet, repeat=n))


class FiniteTree:
    """Exact unnormalized marginals after retaining the supplied node supports."""
    def __init__(self, spaces, kernels, stationary):
        self.spaces = spaces
        self.kernels = kernels
        self.stationary = stationary
        self.adj = {v: [] for v in spaces}
        for u, v in kernels:
            self.adj[u].append(v)
            self.adj[v].append(u)

    def kernel(self, u, v):
        edge = tuple(sorted((u, v)))
        return self.kernels[edge]

    @cache
    def message(self, u, v, x):
        kernel = self.kernel(u, v)
        return sum(
            kernel(x, y) * self.off_path(u, (v,), y)
            for y in self.spaces[u]
        )

    @cache
    def off_path(self, vertex, excluded, value):
        return prod(
            self.message(other, vertex, value) for other in self.adj[vertex] if other not in excluded
        )

    def marginal(self, v):
        return {
            x: self.stationary(x) * self.off_path(v, (), x)
            for x in self.spaces[v]
        }

    def path(self, target, current, parent=None):
        if target == current:
            return (current,)
        for w in self.adj[current]:
            if w != parent:
                found = self.path(target, w, current)
                if found:
                    return (current,) + found
        return ()

    def paired(self, u, v):
        """Endpoint joint weight, also when u and v are not adjacent."""
        path = self.path(v, u)
        previous, *remaining = path
        table = {(x, x): self.stationary(x) * self.off_path(u, (path[1],), x) for x in self.spaces[u]}
        for j, node in enumerate(remaining):
            excluded = (previous,) if j + 1 == len(remaining) else (previous, remaining[j + 1])
            kernel = self.kernel(previous, node)
            table = {
                (x, z): self.off_path(node, excluded, z) * sum(
                    table.get((x, y), 0) * kernel(y, z) for y in self.spaces[previous]
                )
                for x, z in product(self.spaces[u], self.spaces[node])
            }
            previous = node
        return table
