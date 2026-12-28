"""Cut-arc test for finite orchard covering on phylogenetic DAGs of arbitrary degree."""
from dataclasses import dataclass
from itertools import combinations

from level_one import bridges
from network import Network


def masks(labels):
    ordered = sorted(labels)
    for size in range(1, len(ordered) + 1):
        yield from map(frozenset, combinations(ordered, size))


def hierarchy(tree):
    """Leaf clusters of a displayed tree. Vertex names play no role."""
    if tree.reticulations:
        raise ValueError("expected a tree")
    return frozenset(tree.leaves & (tree.descendants(v) | {v}) for v in tree.children)


def project(deck, mask):
    return frozenset(c & mask for c in deck if c & mask)


def update(deck, mask, pair):
    x, y = pair
    if x == y or x not in mask or y not in mask:
        return mask
    blocked = any((x in c) != (y in c) and len(c & mask) >= 2 for c in deck)
    return mask if blocked else mask - {x}


def full_trees(net):
    seen = set()
    for tree in net.restrictions(net.leaves):
        signature = hierarchy(tree)
        if signature not in seen:
            seen.add(signature)
            yield tree


def atoms(net, allow_root=False):
    """A nonterminal cut child is a labelled port above and an ordinary split below."""
    net.validate()
    borders = bridges(net)
    pending = [(net.root, allow_root)]
    while pending:
        root, mode = pending.pop()
        edges = set()
        seen = set()
        stack = [root]
        while stack:
            u = stack.pop()
            if u in seen:
                continue
            seen.add(u)
            for v in sorted(net.children[u]):
                edges.add((u, v))
                if v in net.leaves:
                    continue
                if frozenset((u, v)) in borders:
                    pending.append((v, True))
                else:
                    stack.append(v)
        yield Network(root, frozenset(edges)), mode


def align_row(net, row, survivor, allow_root=False):
    """Preserve all hits ending at the specified leaf with one common row."""
    if survivor not in net.leaves:
        raise ValueError("the designated survivor must be a reference label")
    names = {x: x for x in net.leaves}
    result = []
    for x, y in row:
        successor = net.pick((x, y), allow_root)
        if successor == net:
            raise ValueError("ineffective reference pick")
        if names[x] == survivor and x not in successor.leaves:
            names[x], names[y] = names[y], names[x]
        result.append((names[x], names[y]))
        net = successor
    if net.arcs:
        raise ValueError("incomplete reference row")
    return tuple(result)


def align_cover(net, rows, allow_root=False):
    """Convert a cover using only the reference and its rows."""
    return {align_row(net, row, x, allow_root) for row in rows for x in net.leaves}


def transitions(state, deck, allow_root):
    net, mask = state
    for pair in net.moves(allow_root):
        yield pair, (net.pick(pair, allow_root), update(deck, mask, pair))


@dataclass(frozen=True)
class Trap:
    net: Network
    tree: Network
    mask: frozenset
    states: frozenset
    allow_root: bool

    @property
    def target(self):
        return next(self.tree.restrictions(self.mask))

    def verify(self):
        """Replay forward closure from the start, including all ineffective target picks."""
        deck = hierarchy(self.tree)
        if not self.mask or not self.mask <= self.net.leaves:
            return False
        if all(hierarchy(t) != deck for t in full_trees(self.net)):
            return False
        pending = [(self.net, self.mask)]
        seen = set()
        while pending:
            state = pending.pop()
            if state in seen:
                continue
            net, mask = state
            if state not in self.states or (not net.arcs and len(mask) == 1):
                return False
            seen.add(state)
            pending.extend(t for _, t in transitions(state, deck, self.allow_root))
        return seen == self.states


class MaskSearch:
    """Share residual states across all masks of a fixed full switching."""

    def __init__(self, net, tree, allow_root=False, aligned=False):
        self.net = net
        self.tree = tree
        self.deck = hierarchy(tree)
        self.allow_root = allow_root
        self.aligned = aligned
        self.answers = {}
        if net.leaves != tree.leaves:
            raise ValueError("expected a full switching")

    def solve(self, mask):
        if not mask or not mask <= self.net.leaves:
            raise ValueError("expected a nonempty subset of the displayed labels")
        return self._search((self.net, frozenset(mask)))

    def _search(self, state):
        if state in self.answers:
            return self.answers[state]
        net, mask = state
        answer = None
        if not net.arcs:
            if len(mask) == 1 and (not self.aligned or net.root in mask):
                answer = ()
        else:
            for p, child in transitions(state, self.deck, self.allow_root):
                suffix = self._search(child)
                if suffix is not None:
                    answer = (p,) + suffix
                    break
        self.answers[state] = answer
        return answer

    def trap(self, mask):
        if self.aligned:
            raise ValueError("trap certificates use ordinary terminal acceptance")
        if self.solve(mask) is not None:
            return None
        pending = [(self.net, frozenset(mask))]
        seen = set()
        while pending:
            state = pending.pop()
            if state in seen:
                continue
            if self.answers[state] is not None:
                raise AssertionError("failure has an accepting continuation")
            seen.add(state)
            pending.extend(t for _, t in transitions(state, self.deck, self.allow_root))
        return Trap(self.net, self.tree, frozenset(mask), frozenset(seen), self.allow_root)


def first_trap(net, allow_root=False):
    """A smallest failing mask for a single input, or None."""
    tables = [MaskSearch(net, tree, allow_root) for tree in full_trees(net)]
    for mask in masks(net.leaves):
        for table in tables:
            if table.solve(mask) is None:
                return table.trap(mask)
    return None


def lift(net, target):
    """Replace every selected port by a descendant label in the input graph."""
    representative = {v: min((net.descendants(v) | {v}) & net.leaves) for v in target.leaves}
    rename = lambda v: representative.get(v, v)
    return Network(rename(target.root), frozenset((rename(u), rename(v)) for u, v in target.arcs))


def obstruction(net, allow_root=False):
    """Lift a smallest local obstruction, if one exists."""
    least = None
    for atom, mode in atoms(net, allow_root):
        bad = first_trap(atom, mode)
        if bad is not None and (least is None or len(bad.mask) < len(least.mask)):
            least = bad
    return None if least is None else lift(net, least.target)


def finite_cover(net, allow_root=False):
    return all(first_trap(part, mode) is None for part, mode in atoms(net, allow_root))
