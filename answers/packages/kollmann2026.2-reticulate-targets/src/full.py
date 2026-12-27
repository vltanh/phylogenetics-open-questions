"""Full-family covering at arbitrary level for simple binary networks."""

from math import inf

from level_one import bridges
from network import Network
from network_targets import (
    optimal_size, orchard_obstruction, restriction, tree_child_obstruction,
)


def _complex_atom(net):
    """A component with distinct hybrids, with one leaf per outgoing bridge."""
    cuts = bridges(net)
    hybrids = set(net.reticulations)
    unseen = set(net.children)
    while unseen:
        start = unseen.pop()
        pending = [start]
        block = {start}
        while pending:
            v = pending.pop()
            for w in net.children[v].union(net.parents[v]):
                if w in unseen and frozenset((v, w)) not in cuts:
                    block.add(w)
                    unseen.remove(w)
                    pending.append(w)
        if len(block & hybrids) < 2:
            continue
        root, = (v for v in block if not block.intersection(net.parents[v]))
        arcs = set()
        for u in block:
            for v in net.children[u]:
                if v not in block:
                    v = min(net.leaves & (net.descendants(v) | {v}))
                arcs.add((u, v))
        return Network(root, frozenset(arcs))
    return None


def stuck_display(net):
    """Return a nontrivial target without a pick, or None for level at most one."""
    net.check_binary()
    atom = _complex_atom(net)
    if atom is None:
        return None
    while atom.pairs:
        # Retain both incoming hybrid arcs. Only the second leaf is discarded.
        _, y = atom.pairs[0]
        atom = restriction(atom, atom.leaves - {y})
    return atom


def full_value(net, *, survival=False, tree_child=False):
    """Optimal size for all subnetworks, or infinity when no cover exists."""
    net.check_binary()
    if _complex_atom(net) is not None:
        return inf
    if tree_child and survival and net.reticulations:
        return inf
    missing = tree_child_obstruction(net) if tree_child else orchard_obstruction(net)
    if missing is not None:
        return inf
    return optimal_size(net, survival=survival)
