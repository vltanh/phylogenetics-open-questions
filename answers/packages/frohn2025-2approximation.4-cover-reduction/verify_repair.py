"""Compare the two tree-child augmentations against exact multi-state parsimony."""
from copy import deepcopy
from itertools import product

from reduction import build
from verify import topological_order


def bad_vertices(network):
    return [v for v, children in enumerate(network.children)
            if children and all(len(network.parents[w]) == 2 for w in children)]


def repair(network, alphabet, pendant):
    repaired = deepcopy(network)
    markers = []
    for u in bad_vertices(network):
        retic = network.children[u][0]
        repaired.children[u].remove(retic)
        repaired.parents[retic].remove(u)
        middle = repaired.node()
        repaired.arc(u, middle)
        repaired.arc(middle, retic)
        if pendant:
            # A binary caterpillar with one fresh leaf for each state.
            tips = [repaired.node(s) for s in range(alphabet)]
            while len(tips) > 1:
                top = repaired.node()
                repaired.arc(top, tips.pop())
                repaired.arc(top, tips.pop())
                tips.append(top)
            repaired.arc(middle, tips[0])
        else:
            leaf = repaired.node(0)
            repaired.arc(middle, leaf)
            markers.append(leaf)
    assert not bad_vertices(repaired)
    return repaired, markers


def switching_lists(network):
    order = topological_order(network)
    retics = [v for v in order if len(network.parents[v]) == 2]
    for choices in product(*(network.parents[v] for v in retics)):
        chosen = dict(zip(retics, choices))
        yield [(v, [u for u in network.children[v] if chosen.get(u, v) == v])
               for v in reversed(order)]


def exact(switches, labels, p):
    best = float('inf')
    for sequence in switches:
        costs = {}
        for v, children in sequence:
            if v in labels:
                costs[v] = [0 if i == labels[v] else float('inf') for i in range(p)]
            else:
                costs[v] = [0] * p
                for u in children:
                    change = min(costs[u]) + 1
                    costs[v] = [s + min(change, t) for s, t in zip(costs[v], costs[u])]
        best = min(best, min(costs[sequence[-1][0]]))
    return best


def compare(p, patterns):
    network = build(3, [(0, 1, 2)])
    b = len(bad_vertices(network))
    variable, markers = repair(network, p, False)
    pendant, _ = repair(network, p, True)
    old_trees, variable_trees, pendant_trees = [
        list(switching_lists(n)) for n in (network, variable, pendant)]
    count = 0
    for pattern in patterns:
        character = dict(zip(network.states, pattern))
        original = exact(old_trees, character, p)
        options = [exact(variable_trees, character | dict(zip(markers, states)), p)
                   for states in product(range(p), repeat=b)]
        assert min(options) == original
        assert exact(pendant_trees, pendant.states | character, p) == original + b*(p-1)
        count += 1
    print(f'{count} characters on {p} states, {b} repaired vertices', flush=True)


if __name__ == '__main__':
    compare(2, product(range(2), repeat=8))
    compare(3, [tuple((a*i*i+b*i+c) % 3 for i in range(8))
                for a, b, c in product(range(3), repeat=3)])
