"""A rational Appendix C compiler for rooted TKF91 event models."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod


@dataclass(frozen=True)
class Branch:
    birth: Fraction
    extinct: Fraction
    homologous: Fraction
    new: Fraction
    substitution: tuple

    def __post_init__(self):
        for field in ("birth", "extinct", "homologous", "new"):
            object.__setattr__(self, field, Fraction(getattr(self, field)))
        matrix = tuple(tuple(Fraction(weight) for weight in row) for row in self.substitution)
        object.__setattr__(self, "substitution", matrix)

    @property
    def immortal_stop(self):
        return 1 - self.birth


@dataclass(frozen=True)
class Event:
    alive: frozenset
    copied: tuple
    resets: tuple
    mass: Fraction


@dataclass(frozen=True)
class Arc:
    source: int
    target: int
    mass: Fraction
    batch: tuple
    emission: object


class TKF91:
    """Compile rational event factors with an ordered rooted binary tree.

    Nodes are numbered 0 through len(children)-1. The rows of observed
    sequences follow the leaves in left-to-right traversal order. Supply
    the equilibrium birth factor at the root, and the actual TKF91
    factors and stationary substitution matrices on the other nodes.
    """

    def __init__(self, children, root, branches, stationary):
        children = tuple(tuple(nodes) for nodes in children)
        branches = tuple(branches)
        self.children = children
        self.root = root
        self.branches = branches
        stationary = tuple(Fraction(weight) for weight in stationary)
        self.stationary = stationary
        self.alphabet = tuple(range(len(stationary)))
        if not stationary or any(a <= 0 for a in stationary) or sum(stationary) != 1:
            raise ValueError("stationary alphabet weights must be positive and sum to one")
        if len(children) != len(branches) or not 0 <= root < len(children):
            raise ValueError("expected one branch specification per valid node index")
        self.subtrees = {}
        order = []

        def visit(node):
            if not 0 <= node < len(children) or node in self.subtrees:
                raise ValueError("children must describe a rooted tree")
            self.subtrees[node] = frozenset()
            if len(children[node]) not in (0, 2):
                raise ValueError("the reference compiler expects a binary rooted tree")
            complete = {node}
            for descendant in children[node]:
                complete.update(visit(descendant))
            self.subtrees[node] = frozenset(complete)
            order.append(node)
            return complete

        visit(root)
        if len(order) != len(children):
            raise ValueError("tree has unreachable nodes")
        self.leaves = tuple(n for n in order if not children[n])
        self.leaf_rows = {leaf: i for i, leaf in enumerate(self.leaves)}
        self.blackout = {
            node: self.subtrees[node] | frozenset(other for other in order[:i]
                if not self.subtrees[node] & self.subtrees[other])
            for i, node in enumerate(order)
        }
        for node, branch in enumerate(branches):
            if not 0 <= branch.birth < 1:
                raise ValueError("birth factor must be in [0,1)")
            if node == root:
                continue
            if not 0 <= branch.extinct <= 1 or min(branch.homologous, branch.new) < 0:
                raise ValueError("invalid survival factors")
            if branch.homologous + branch.new != (1 - branch.extinct) * branch.immortal_stop:
                raise ValueError("branch factors violate the TKF91 normalization")
            P = branch.substitution
            if len(P) != len(self.alphabet) or any(
                len(row) != len(self.alphabet) or min(row) < 0 or sum(row) != 1 for row in P
            ):
                raise ValueError("substitution rows must be nonnegative probability vectors")
            if tuple(sum(stationary[i] * P[i][j] for i in self.alphabet)
                     for j in self.alphabet) != stationary:
                raise ValueError("substitution matrix must preserve the equilibrium distribution")

    @cache
    def continuations(self, node):
        # The parent event already creates a residue at this node.
        descendants = []
        for child in self.children[node]:
            branch = self.branches[child]
            options = [Event(frozenset(), (), (), branch.extinct)]
            for event in self.continuations(child):
                options.extend((
                    Event(event.alive, ((node, child),) + event.copied,
                          event.resets, branch.homologous * event.mass),
                    Event(event.alive, event.copied, (child,) + event.resets, branch.new * event.mass)
                ))
            descendants.append([event for event in options if event.mass > 0])
        return tuple(Event(
            frozenset({node}).union(*(event.alive for event in events)),
            tuple(edge for event in events for edge in event.copied),
            tuple(reset for event in events for reset in event.resets),
            prod((event.mass for event in events), start=Fraction(1))
        ) for events in product(*descendants))

    def decoration(self, root, event):
        copied_children = defaultdict(list)
        for parent, child in event.copied:
            copied_children[parent].append(child)

        def leaf_mask(node):
            if node in self.leaf_rows:
                return 1 << self.leaf_rows[node]
            return sum(leaf_mask(child) for child in copied_children[node])

        roots = (root,) + event.resets
        batch = tuple(sorted(mask for node in roots if (mask := leaf_mask(node))))

        def emit(words, prefix):
            def messages(node):
                if node in self.leaf_rows:
                    row = self.leaf_rows[node]
                    nucleotide = words[row][prefix[row]]
                    return tuple(int(a == nucleotide) for a in self.alphabet)
                vector = [Fraction(1)] * len(self.alphabet)
                for child in copied_children[node]:
                    child_message = messages(child)
                    matrix = self.branches[child].substitution
                    for a in self.alphabet:
                        vector[a] *= sum(matrix[a][b] * child_message[b] for b in self.alphabet)
                return vector

            return prod(sum(p * x for p, x in zip(self.stationary, messages(node))) for node in roots)

        return batch, emit

    def compile(self):
        start = self.subtrees[self.root]
        states, indices = [start], {start: 0}
        stops, arcs = [], []
        templates = {
            node: tuple((event, *self.decoration(node, event)) for event in self.continuations(node))
            for node in self.subtrees if self.branches[node].birth > 0
        }

        @cache
        def raw_stop(state):
            return prod((self.branches[node].immortal_stop for node in state), start=Fraction(1))

        for state in states:
            source = indices[state]
            stop = raw_stop(state)
            stops.append(stop)
            outgoing = stop
            for node in sorted(state):
                for event, batch, emit in templates.get(node, ()):
                    new_state = (state - self.blackout[node]) | event.alive
                    if new_state not in indices:
                        indices[new_state] = len(states)
                        states.append(new_state)
                    mass = stop * self.branches[node].birth * event.mass / raw_stop(new_state)
                    outgoing += mass
                    arcs.append(Arc(source, indices[new_state], mass, batch, emit))
            if outgoing != 1:
                raise ValueError(f"Appendix C transitions did not normalize in state {state}: {outgoing}")
        return tuple(stops), tuple(arcs)
