"""Rational reference fit for an unrooted general Markov phylo-HMM."""

from dataclasses import dataclass
from fractions import Fraction as F
from math import prod


def transposed(a):
    return [list(col) for col in zip(*a, strict=True)]


def multiply(a, b):
    cols = transposed(b)
    return [[sum(x*y for x,y in zip(row,col,strict=True)) for col in cols] for row in a]


def identity(q):
    return [[F(i == j) for j in range(q)] for i in range(q)]


def zeros(q):
    return [[F(0)]*q for _ in range(q)]


@dataclass
class Model:
    parent: tuple[int, ...]
    marginals: list[list[F]]
    joints: list[list[list[F]]]
    depths: tuple[int, ...]
    initial: list[F]
    switch: list[list[F]]

    def __post_init__(self):
        self.n = len(self.parent)
        self.k = len(self.depths)
        if not self.n or len(self.marginals) != self.n or len(self.joints) != self.n - 1:
            raise ValueError("expected a nonempty tree with a marginal per node and a joint per edge")
        self.q = len(self.marginals[0])
        if not self.q or any(len(row) != self.q for row in self.marginals):
            raise ValueError("vertex marginals must use a common nonempty alphabet")
        if (type(self.parent[0]) is not int or self.parent[0] != -1
                or any(type(p) is not int or not 0 <= p < v for v, p in enumerate(self.parent[1:], 1))):
            raise ValueError("parent indices must precede their children")
        if (not self.k or len(self.initial) != self.k or len(self.switch) != self.k
                or any(len(row) != self.k for row in self.switch)
                or any(type(depth) is not int or depth < 0 for depth in self.depths)):
            raise ValueError("invalid rate-class Markov chain or depth grid")
        if any(len(joint) != self.q or any(len(row) != self.q for row in joint)
               for joint in self.joints):
            raise ValueError("edge joints must be square tables on the common alphabet")

        self.marginals = [[F(x) for x in row] for row in self.marginals]
        self.joints = [[[F(x) for x in row] for row in joint] for joint in self.joints]
        self.initial = [F(x) for x in self.initial]
        self.switch = [[F(x) for x in row] for row in self.switch]
        distributions = self.marginals + [self.initial] + self.switch
        if any(min(row) <= 0 or sum(row) != 1 for row in distributions):
            raise ValueError("probability vectors must be positive and sum to one")

        self.children = [[] for _ in self.parent]
        for v, p in enumerate(self.parent[1:], 1):
            self.children[p].append(v)
            joint = self.joints[v - 1]
            if ([sum(row) for row in joint] != self.marginals[p]
                    or [sum(col) for col in transposed(joint)] != self.marginals[v]
                    or any(x <= 0 for row in joint for x in row)):
                raise ValueError("positive joint tables must agree on vertex marginals")

    def microsteps(self, v, depth):
        p = self.parent[v]
        joint = self.joints[v-1]
        forward = [[joint[a][b]/self.marginals[p][a] for b in range(self.q)]
                   for a in range(self.q)]
        reverse = [[joint[a][b]/self.marginals[v][b] for a in range(self.q)]
                   for b in range(self.q)]
        return [forward, reverse]*depth + [forward]

    def products(self):
        result = []
        for depth in self.depths:
            matrices = [None]
            for v in range(1, self.n):
                p = identity(self.q)
                for step in self.microsteps(v, depth):
                    p = multiply(p, step)
                matrices.append(p)
            result.append(matrices)
        return result

    def site(self, observations, matrices, counts=True):
        if len(observations) != self.n or any(
                x is not None and (type(x) is not int or not 0 <= x < self.q) for x in observations):
            raise ValueError("provide one alphabet index or None per vertex")
        mask = [[F(x is None or x == a) for a in range(self.q)] for x in observations]
        inside = [None]*self.n
        sent = [None]*self.n
        for v in reversed(range(self.n)):
            inside[v] = [mask[v][a]*prod(sent[w][a] for w in self.children[v])
                         for a in range(self.q)]
            if v:
                sent[v] = [sum(matrices[v][a][b]*inside[v][b] for b in range(self.q))
                           for a in range(self.q)]
        p = sum(self.marginals[0][a]*inside[0][a] for a in range(self.q))
        if not counts:
            return p
        outside = [self.marginals[0]] + [None]*(self.n-1)
        joints = [None]*self.n
        for v in range(1,self.n):
            u = self.parent[v]
            # Positive transition rows make every child's message positive.
            other = [outside[u][a]*inside[u][a]/sent[v][a] for a in range(self.q)]
            outside[v] = [sum(other[a]*matrices[v][a][b] for a in range(self.q))
                          for b in range(self.q)]
            joints[v] = [[other[a]*inside[v][b]/p for b in range(self.q)]
                         for a in range(self.q)]
            # Entries are posterior endpoint probabilities divided by the edge transition.
        root = [self.marginals[0][a]*inside[0][a]/p for a in range(self.q)]
        return p, root, joints

    def evaluate(self, columns, counts=True):
        if not columns:
            raise ValueError("at least one column is required")
        matrices = self.products()
        sites = [[self.site(column, matrices[c], counts=counts) for c in range(self.k)]
                 for column in columns]
        emissions = [[rec[0] for rec in row] for row in sites] if counts else sites
        fwd = [[a*b for a,b in zip(self.initial,emissions[0],strict=True)]]
        for likelihoods in emissions[1:]:
            fwd.append([likelihoods[c]*sum(fwd[-1][b]*self.switch[b][c] for b in range(self.k))
                        for c in range(self.k)])
        probability = sum(fwd[-1])
        if not counts:
            return probability

        bwd = [[F(1)]*self.k]
        for likelihoods in reversed(emissions[1:]):
            bwd.append([sum(self.switch[b][c]*likelihoods[c]*bwd[-1][c] for c in range(self.k))
                        for b in range(self.k)])
        bwd.reverse()
        posterior = [[fwd[i][c]*bwd[i][c]/probability for c in range(self.k)]
                     for i in range(len(columns))]
        switches = [[sum(fwd[i][b]*self.switch[b][c]*emissions[i+1][c]*bwd[i+1][c]/probability
                         for i in range(len(columns)-1)) for c in range(self.k)]
                    for b in range(self.k)]

        root = [sum(posterior[i][c]*sites[i][c][1][a]
                    for i in range(len(columns)) for c in range(self.k)) for a in range(self.q)]
        ecounts = [zeros(self.q) for _ in self.joints]
        departure = [[F(0)]*self.q for _ in self.parent]
        for c, depth in enumerate(self.depths):
            for v in range(1,self.n):
                u = self.parent[v]
                score = [[sum(posterior[i][c]*sites[i][c][2][v][a][b]
                               for i in range(len(columns))) for b in range(self.q)]
                         for a in range(self.q)]
                steps = self.microsteps(v, depth)
                prefixes = [identity(self.q)]
                suffixes = [identity(self.q)]
                for step in steps:
                    prefixes.append(multiply(prefixes[-1], step))
                for step in reversed(steps):
                    suffixes.append(multiply(step, suffixes[-1]))
                for j, step in enumerate(steps):
                    adjoint = multiply(multiply(transposed(prefixes[j]), score),
                                       transposed(suffixes[-j-2]))
                    for a in range(self.q):
                        for b in range(self.q):
                            w = step[a][b]*adjoint[a][b]
                            if j % 2 == 0:
                                ecounts[v-1][a][b] += w
                                departure[u][a] += w
                            else:
                                ecounts[v-1][b][a] += w
                                departure[v][a] += w
        return probability, posterior, switches, root, ecounts, departure

    def fit_step(self, columns):
        probability, posterior, switches, root, ecounts, departure = self.evaluate(columns)
        vweights = [[((root[a] if v == 0 else 0)-departure[v][a])/self.marginals[v][a]
                     for a in range(self.q)] for v in range(self.n)]
        eweights = [[[ecounts[v-1][a][b]/self.joints[v-1][a][b] for b in range(self.q)]
                     for a in range(self.q)] for v in range(1,self.n)]
        choices = [None]*self.n
        opt = [None]*self.n
        for v in reversed(range(self.n)):
            opt[v] = [vweights[v][a] + sum(choices[w][a][0] for w in self.children[v])
                      for a in range(self.q)]
            if v:
                choices[v] = [max((eweights[v-1][a][b]+opt[v][b], b) for b in range(self.q))
                              for a in range(self.q)]
        values = [max(range(self.q), key=opt[0].__getitem__)]
        for v in range(1,self.n):
            values.append(choices[v][values[self.parent[v]]][1])
        score = sum(vweights[v][a]*self.marginals[v][a]
                    for v in range(self.n) for a in range(self.q))
        score += sum(eweights[v-1][a][b]*self.joints[v-1][a][b]
                     for v in range(1,self.n) for a in range(self.q) for b in range(self.q))

        # A positive derivative gives a strictly increasing sufficiently small step.
        improved = self
        best = probability
        if opt[0][values[0]] > score:
            weight = F(1,2)
            while True:
                mu = [[(1-weight)*self.marginals[v][a]+weight*(a == values[v])
                       for a in range(self.q)] for v in range(self.n)]
                q = [[[(1-weight)*self.joints[v-1][a][b]+
                       weight*(a == values[self.parent[v]] and b == values[v])
                       for b in range(self.q)] for a in range(self.q)] for v in range(1,self.n)]
                candidate = Model(self.parent,mu,q,self.depths,self.initial,self.switch)
                check = candidate.evaluate(columns,counts=False)
                if check > probability:
                    improved, best = candidate, check
                    break
                weight /= 2

        # Recompute the rate-chain posterior at the new edge parameters.
        _, posterior, switches, _, _, _ = improved.evaluate(columns)
        transition = [
            [x/sum(row) for x in row] if sum(row) else improved.switch[b]
            for b,row in enumerate(switches)
        ]
        candidate = Model(self.parent,improved.marginals,improved.joints,self.depths,
                          posterior[0],transition)
        result = candidate.evaluate(columns,counts=False)
        if result < best:
            raise AssertionError("rate-chain update decreased likelihood")
        return candidate, result
