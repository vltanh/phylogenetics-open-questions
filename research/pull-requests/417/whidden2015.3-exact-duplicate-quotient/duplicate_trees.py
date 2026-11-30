"""Exact duplicate-label reduction for rooted binary phylogenies.

Trees are nested pairs with nonnegative integer leaf colours. A fixed outgroup
turns an unrooted phylogeny into this representation; its pendant edge is kept
separately. Colours must preserve *all* observations and prior information.

This module retains every leaf and every continuous branch coordinate. It never
deletes a sequence or makes its copies monophyletic. Canonicalization orders
topology only, not branch lengths. See docs/paper.pdf for the reference measure.
Only Python's standard library is used.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import comb, factorial, exp, log
import random
from typing import Callable

Tree = int | tuple["Tree", "Tree"]


class Canonicalizer:
    """Exact AHU-style interning in a common registry; no digest collisions.

    Integer identifiers are comparable only within this registry. Persistent
    dictionaries have expected O(n) time; a balanced dictionary gives O(n log n).
    The iterative traversal also supports long caterpillars.
    """
    def __init__(self):
        self.registry: dict[tuple, int] = {}

    def intern(self, key: tuple) -> int:
        if key not in self.registry:
            self.registry[key] = len(self.registry)
        return self.registry[key]

    def analyze(self, tree: Tree) -> tuple[Tree, int, int, Counter]:
        todo = [(tree, False)]
        results, counts = [], Counter()
        while todo:
            node, done = todo.pop()
            if isinstance(node, int):
                if node < 0:
                    raise ValueError("Colours must be nonnegative integers")
                counts[node] += 1
                results.append((node, self.intern((0, node)), 0))
            elif not isinstance(node, tuple) or len(node) != 2:
                raise ValueError("A tree is an integer leaf or a binary tuple")
            elif not done:
                todo.append((node, True))
                todo.append((node[1], False))
                todo.append((node[0], False))
            else:
                right, left = results.pop(), results.pop()
                if left[1] > right[1]:
                    left, right = right, left
                result = ((left[0], right[0]), self.intern((1, left[1], right[1])),
                          left[2] + right[2] + int(left[1] == right[1]))
                results.append(result)
        if len(results) != 1:
            raise ValueError("Invalid tree")
        return (*results[0], counts)

    def topology(self, tree: Tree) -> tuple[Tree, int]:
        """Canonicalize in O(n) expected time without colour-count vectors."""
        todo, results = [(tree, False)], []
        while todo:
            node, done = todo.pop()
            if isinstance(node, int):
                if node < 0:
                    raise ValueError("Negative colour")
                results.append((node, self.intern((0, node))))
            elif not isinstance(node, tuple) or len(node) != 2:
                raise ValueError("Not a binary tree")
            elif not done:
                todo.extend([(node, True), (node[1], False), (node[0], False)])
            else:
                right, left = results.pop(), results.pop()
                if left[1] > right[1]:
                    left, right = right, left
                results.append(((left[0], right[0]), self.intern((1, left[1], right[1]))))
        return results[0]


def orbit_size(tree: Tree, canon: Canonicalizer | None = None) -> int:
    """Number of labelled topologies represented by a coloured topology."""
    _, _, symmetry, counts = (canon or Canonicalizer()).analyze(tree)
    numerator = 1
    for count in counts.values():
        numerator *= factorial(count)
    denominator = 1 << symmetry
    answer, remainder = divmod(numerator, denominator)
    if remainder:
        raise AssertionError("Colour automorphism order must divide colour permutations")
    return answer


class TreeView:
    """An iterative flat view. Edge coordinates are indexed by child id - 1."""
    def __init__(self, tree: Tree):
        self.nodes, self.parent, self.side = [], [], []
        self.children, self.colour = [], []
        todo = [(tree, -1, -1)]
        while todo:
            node, parent, side = todo.pop()
            i = len(self.nodes)
            self.nodes.append(node)
            self.parent.append(parent)
            self.side.append(side)
            self.children.append(None)
            self.colour.append(node if isinstance(node, int) else None)
            if parent >= 0:
                self.children[parent][side] = i
            if not isinstance(node, int):
                if not isinstance(node, tuple) or len(node) != 2:
                    raise ValueError("Not a binary tree")
                self.children[i] = [-1, -1]
                todo.extend([(node[1], i, 1), (node[0], i, 0)])

    @property
    def edges(self) -> int:
        return len(self.nodes) - 1

    def path(self, i: int) -> tuple[int, ...]:
        path = []
        while self.parent[i] >= 0:
            path.append(self.side[i])
            i = self.parent[i]
        return tuple(reversed(path))


def replace_at(tree: Tree, path: tuple[int, ...], replacement: Tree) -> Tree:
    ancestors, node = [], tree
    for side in path:
        ancestors.append((node, side))
        node = node[side]
    out = replacement
    for parent, side in reversed(ancestors):
        out = (out, parent[1]) if side == 0 else (parent[0], out)
    return out


def nni_move(tree: Tree, path: tuple[int, ...], child: int) -> Tree:
    """Swap one child of a nonroot internal node with that node's sibling."""
    if not path or child not in (0, 1):
        raise ValueError("NNI needs a nonroot internal node and child 0 or 1")
    parent = tree
    for side in path[:-1]:
        parent = parent[side]
    side = path[-1]
    node, sibling = parent[side], parent[1 - side]
    if isinstance(node, int):
        raise ValueError("NNI node must be internal")
    new_node = (sibling, node[1]) if child == 0 else (node[0], sibling)
    new_parent = (new_node, node[child]) if side == 0 else (node[child], new_node)
    return replace_at(tree, path[:-1], new_parent)


def nni_multiplicities(tree: Tree, canon: Canonicalizer) -> dict[int, tuple[Tree, int]]:
    """Exact coloured destination counts, including moves to the current colour tree.

    There are 2(n-2) raw moves on a rooted n-tip tree. This diagnostic enumerator
    takes O(n^2) expected time and O(n^2) output storage in the worst case. The
    sampler below generates one raw move and does not enumerate this table.
    """
    view, result = TreeView(tree), {}
    for node in range(1, len(view.nodes)):
        if view.children[node] is None:
            continue
        for child in (0, 1):
            out, key = canon.topology(nni_move(tree, view.path(node), child))
            old = result.get(key)
            result[key] = (out, 1 if old is None else old[1] + 1)
    return result


def random_nni(tree: Tree, rng: random.Random, canon: Canonicalizer) -> Tree:
    view = TreeView(tree)
    candidates = [i for i in range(1, len(view.nodes)) if view.children[i] is not None]
    if not candidates:
        return tree
    i = rng.choice(candidates)
    return canon.topology(nni_move(tree, view.path(i), rng.randrange(2)))[0]


@dataclass(frozen=True)
class State:
    tree: Tree
    lengths: tuple[float, ...]


@dataclass(frozen=True)
class ExponentialProposal:
    rate: float = 1.0
    lower: float = 0.0

    def __post_init__(self):
        if self.rate <= 0 or self.lower < 0:
            raise ValueError("Positive rate and nonnegative lower endpoint required")

    def draw(self, count: int, rng: random.Random) -> tuple[float, ...]:
        return tuple(self.lower + rng.expovariate(self.rate) for _ in range(count))

    def logpdf(self, lengths: tuple[float, ...]) -> float:
        if any(t < self.lower for t in lengths):
            return -float("inf")
        return len(lengths) * log(self.rate) - self.rate * sum(t - self.lower for t in lengths)


def mh_step(state: State, log_weight: Callable[[Tree, tuple[float, ...]], float],
            proposal: ExponentialProposal, rng: random.Random,
            canon: Canonicalizer, lazy_probability: float = 0.5) -> tuple[State, bool]:
    """Exact raw-NNI / independent-length MH on the full coloured chart.

    log_weight is the log posterior density of ONE labelled topology, including
    its branch prior, not the colour-orbit mass. All colour permutations must
    preserve it. The m(C) factors cancel against NNI multiplicities. Every
    positive-dimensional branch coordinate is retained. No mixing-time claim.
    The current tree must use canon's topology ordering. An optional extra stem
    or outgroup edge is allowed as the last length coordinate.
    """
    if not 0 <= lazy_probability < 1:
        raise ValueError("Laziness must lie in [0,1)")
    if len(state.lengths) not in (TreeView(state.tree).edges, TreeView(state.tree).edges + 1):
        raise ValueError("Incorrect branch-vector dimension")
    if rng.random() < lazy_probability:
        return state, False
    tree = random_nni(state.tree, rng, canon)
    lengths = proposal.draw(len(state.lengths), rng)
    ratio = (log_weight(tree, lengths) - log_weight(state.tree, state.lengths)
             + proposal.logpdf(state.lengths) - proposal.logpdf(lengths))
    if log(max(rng.random(), 1e-300)) < min(0.0, ratio):
        return State(tree, lengths), True
    return state, False


def clade_support(tree: Tree, requested_counts: dict[int, int]) -> Fraction:
    """Exact conditional support of a NAMED clade with this colour profile.

    Average this quantity over coloured posterior draws. It is the uniform-label
    conditional probability, not an empirical MCMC convergence certificate.
    Root and singleton clades are included. An empty requested set has support 0.
    """
    view, profiles = TreeView(tree), {}
    for i in reversed(range(len(view.nodes))):
        children = view.children[i]
        profiles[i] = (Counter({view.colour[i]: 1}) if children is None
                       else profiles[children[0]] + profiles[children[1]])
    request = Counter({k: v for k, v in requested_counts.items() if v})
    if any(v < 0 for v in requested_counts.values()):
        raise ValueError("Negative requested count")
    if not request:
        return Fraction(0)
    if any(request[k] > profiles[0][k] for k in request):
        raise ValueError("Clade requests more labels of a colour than exist")
    denominator = 1
    for colour, count in profiles[0].items():
        denominator *= comb(count, request[colour])
    return Fraction(sum(profile == request for profile in profiles.values()), denominator)


def relabel(tree: Tree, colour_labels: dict[int, list[int]], rng: random.Random) -> Tree:
    """Uniform independent bijection of each colour's labels onto leaf slots."""
    labels = {k: list(v) for k, v in colour_labels.items()}
    for values in labels.values():
        rng.shuffle(values)
    view, built = TreeView(tree), {}
    for i in reversed(range(len(view.nodes))):
        children = view.children[i]
        if children is None:
            colour = view.colour[i]
            if not labels.get(colour):
                raise ValueError("Insufficient labels")
            built[i] = labels[colour].pop()
        else:
            built[i] = (built[children[0]], built[children[1]])
    if any(labels.values()):
        raise ValueError("Unused labels")
    return built[0]


def markov_site_probability(tree: Tree, states: dict[int, int], matrices,
                            root_probs, anchor_state: int | None = None):
    """Ordinary finite-state pruning, retaining all tips and branch coordinates.

    matrices[i-1] is the transition matrix for edge to nonroot node i in TreeView.
    If anchor_state is supplied, the final matrix is a pendant outgroup edge.
    Exact Fraction inputs give exact output; floating inputs give floating output.
    """
    view, k, partial = TreeView(tree), len(root_probs), {}
    expected = view.edges + (anchor_state is not None)
    if len(matrices) != expected:
        raise ValueError("Wrong transition-matrix count")
    for i in reversed(range(len(view.nodes))):
        children = view.children[i]
        if children is None:
            partial[i] = [int(s == states[view.colour[i]]) for s in range(k)]
        else:
            vector = []
            for s in range(k):
                value = 1
                for child in children:
                    matrix = matrices[child - 1]
                    value *= sum(matrix[s][t] * partial[child][t] for t in range(k))
                vector.append(value)
            partial[i] = vector
    return sum(root_probs[s] * partial[0][s]
               * (1 if anchor_state is None else matrices[-1][s][anchor_state])
               for s in range(k))


def cfn_site_probability(tree: Tree, states: dict[int, int], fidelities,
                         anchor_state: int | None = None):
    half = Fraction(1, 2)
    matrices = [(((1 + r) * half, (1 - r) * half),
                 ((1 - r) * half, (1 + r) * half)) for r in fidelities]
    return markov_site_probability(tree, states, matrices, (half, half), anchor_state)


def demo(seed: int = 20261129, steps: int = 1000) -> dict:
    """Executable continuous-posterior example, not a convergence benchmark."""
    rng, canon = random.Random(seed), Canonicalizer()
    tree = canon.topology(((0, 0), (0, 1)))[0]
    proposal = ExponentialProposal(rate=2.0)
    state = State(tree, proposal.draw(TreeView(tree).edges, rng))

    def log_weight(t, lengths):
        fidelity = tuple(exp(-2 * b) for b in lengths)
        likelihood = cfn_site_probability(t, {0: 0, 1: 1}, fidelity)
        return log(float(likelihood)) + proposal.logpdf(lengths)

    accepted, average = 0, 0.0
    for _ in range(steps):
        state, moved = mh_step(state, log_weight, proposal, rng, canon)
        accepted += moved
        average += float(clade_support(state.tree, {0: 2}))
    return {"steps": steps, "accepted": accepted,
            "illustrative_named_pair_support": average / steps,
            "note": "smoke run only; no convergence or speedup claim"}


if __name__ == "__main__":
    import json
    print(json.dumps(demo(), indent=2))
