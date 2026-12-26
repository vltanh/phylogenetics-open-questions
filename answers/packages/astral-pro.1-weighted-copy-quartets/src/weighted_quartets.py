"""Linear per-tripartition scoring of normalized weighted copy quartets."""
from collections import Counter, defaultdict
from fractions import Fraction


def edge(u, v):
    return (u, v) if u < v else (v, u)


class GeneTree:
    """An unrooted adjacency list with species labels at the gene-copy leaves."""

    def __init__(self, adjacency, species, failure, pendant, weights=None):
        self.adj = adjacency
        self.species = species
        self.failure = failure
        self.pendant = pendant
        self.prior = weights
        if self.prior is None:
            sizes = Counter(species.values())
            self.prior = {i: Fraction(1, sizes[s]) for i, s in species.items()}

        n = len(adjacency)
        self.parent = [0] * n
        self.depth = [0] * n
        self.order = []
        stack = [0]
        while stack:
            u = stack.pop()
            self.order.append(u)
            for v in reversed(adjacency[u]):
                if v != self.parent[u]:
                    self.parent[v] = u
                    self.depth[v] = self.depth[u] + 1
                    stack.append(v)
        self.entry = [0] * n
        self.subtree_size = [1] * n
        for i, u in enumerate(self.order):
            self.entry[u] = i
        for u in reversed(self.order[1:]):
            self.subtree_size[self.parent[u]] += self.subtree_size[u]
        self.ancestors = [self.parent]
        for _ in range(n.bit_length()):
            earlier = self.ancestors[-1]
            self.ancestors.append([earlier[earlier[u]] for u in range(n)])

        nonzero_product = [Fraction(1)] * n
        zero_count = [0] * n
        for u in self.order[1:]:
            v = self.parent[u]
            factor = pendant[edge(u, v)]
            nonzero_product[u] = nonzero_product[v] * (factor if factor else 1)
            zero_count[u] = zero_count[v] + (factor == 0)

        species_leaves = defaultdict(list)
        for u in self.order:
            if u in species:
                species_leaves[species[u]].append(u)
        self.virtual = {}
        for label, copies in species_leaves.items():
            if len(copies) < 2:
                continue
            nodes = set(copies) | {self.lca(a, b) for a, b in zip(copies, copies[1:])}
            nodes = sorted(nodes, key=self.entry.__getitem__)
            parents = [-1] * len(nodes)
            factors = [Fraction(1)] * len(nodes)
            indices = [0]
            for j, u in enumerate(nodes[1:], start=1):
                while not self.ancestor(nodes[indices[-1]], u):
                    indices.pop()
                parents[j] = indices[-1]
                v = nodes[parents[j]]
                factors[j] = (nonzero_product[u] / nonzero_product[v]
                              if zero_count[u] == zero_count[v] else 0)
                indices.append(j)
            self.virtual[label] = (nodes, parents, factors)

    def ancestor(self, u, v):
        return self.entry[u] <= self.entry[v] < self.entry[u] + self.subtree_size[u]

    def lca(self, u, v):
        if self.ancestor(u, v):
            return u
        if self.ancestor(v, u):
            return v
        for ancestors in reversed(self.ancestors):
            earlier = ancestors[u]
            if not self.ancestor(earlier, v):
                u = earlier
        return self.parent[u]

    def directed(self, factor, base):
        """Sum directed incoming messages and exclude the recipient."""
        answer = {}
        for u in reversed(self.order[1:]):
            v = self.parent[u]
            answer[u, v] = base(u, v) + sum(
                factor(u, x) * answer[x, u] for x in self.adj[u] if x != v
            )
        for u in self.order:
            incoming = {x: factor(u, x) * answer[x, u] for x in self.adj[u]}
            total = sum(incoming.values())
            for v in self.adj[u]:
                if self.parent[v] == u:
                    answer[u, v] = base(u, v) + total - incoming[v]
        return answer

    def pair_sources(self, left, right, same=False):
        """Copies in two distinct anchor arms other than the connector."""
        result = {}
        for u, neighbors in enumerate(self.adj):
            a = [self.pendant[edge(u, v)] * left[v, u] for v in neighbors]
            b = [self.pendant[edge(u, v)] * right[v, u] for v in neighbors]
            a_total, b_total = sum(a), sum(b)
            diagonal = sum(x*y for x, y in zip(a, b, strict=True))
            for v, x, y in zip(neighbors, a, b, strict=True):
                value = (a_total-x) * (b_total-y) - diagonal + x*y
                result[u, v] = value * Fraction(1, 2) if same else value
        return result

    def collision(self, incoming, coloring, repeated):
        """Contribution of same-species copy pairs in the repeated group."""
        half = [sum(incoming[u, v] for v in neighbors) * Fraction(1, 2)
                for u, neighbors in enumerate(self.adj)]
        prefix = [0] * len(self.adj)
        for u in self.order[1:]:
            v = self.parent[u]
            prefix[u] = prefix[v] + half[u] + half[v] - incoming[u, v] - incoming[v, u]
        result = 0
        for species, (nodes, parents, factors) in self.virtual.items():
            if coloring.get(species) != repeated:
                continue
            weighted = [self.prior.get(u, 0) if self.species.get(u) == species else 0
                        for u in nodes]
            additive = [value * half[u] for u, value in zip(nodes, weighted, strict=True)]
            for j in range(len(nodes) - 1, 0, -1):
                p = parents[j]
                r = factors[j]
                contribution = r * weighted[j]
                shift = prefix[nodes[j]] - prefix[nodes[p]]
                path_value = r * (additive[j] + shift * weighted[j])
                result += path_value * weighted[p] + contribution * additive[p]
                weighted[p] += contribution
                additive[p] += path_value
        return result

    def score_tripartition(self, coloring, use_support=True, locus_weight=1):
        """Count weight at this candidate anchor, before the global factor 1/2."""
        masses = [
            self.directed(
                lambda u, v: self.pendant[edge(u, v)],
                lambda u, v: self.prior.get(u, 0) if coloring.get(self.species.get(u)) == c else 0
            )
            for c in range(3)
        ]
        result = 0
        for c in range(3):
            a, b = [index for index in range(3) if index != c]
            source = self.pair_sources(masses[a], masses[b])
            target = self.pair_sources(masses[c], masses[c], same=True)

            def one_kernel(factor):
                message = self.directed(factor, lambda u, v: source[u, v])
                incoming = {(v, u): factor(u, v) * value for (u, v), value in message.items()}
                total = sum(incoming[u, v] * value for (u, v), value in target.items())
                return total - self.collision(incoming, coloring, c)

            result += one_kernel(lambda u, v: 1)
            if use_support:
                result -= one_kernel(lambda u, v: self.failure[edge(u, v)])
        return locus_weight * result
