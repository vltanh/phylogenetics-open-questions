"""Check the pair-test and ancestral reconstruction by literal enumeration."""

from collections import deque
from itertools import combinations, product

from verify import scaffold


def graph_from_edges(edges):
    graph = {}
    for left, right in edges:
        graph.setdefault(left, set()).add(right)
        graph.setdefault(right, set()).add(left)
    return graph


def components(graph, vertices):
    pending = set(vertices)
    count = 0
    while pending:
        stack = [pending.pop()]
        count += 1
        while stack:
            for vertex in graph[stack.pop()] & pending:
                pending.remove(vertex)
                stack.append(vertex)
    return count


def topologies(leaves):
    """Generate every unrooted binary topology by inserting the final leaf."""
    if leaves == 3:
        yield [(leaf, -1) for leaf in range(3)]
        return
    for edges in topologies(leaves - 1):
        for index, (left, right) in enumerate(edges):
            interior = 2 - leaves
            yield edges[:index] + edges[index + 1:] + [
                (left, interior), (right, interior), (interior, leaves - 1)
            ]


def span(graph, terminals):
    """Peel unneeded leaves to obtain a minimal terminal subtree."""
    kept = set(graph)
    removable = kept.difference(terminals)
    queue = deque(v for v in removable if len(graph[v]) == 1)
    while queue:
        vertex = queue.popleft()
        kept.remove(vertex)
        for neighbor in graph[vertex] & removable & kept:
            if len(graph[neighbor] & kept) == 1:
                queue.append(neighbor)
    return kept


def can_extend(graph, terminal_colors, required, alphabet):
    interior = sorted(set(graph) - terminal_colors.keys())
    for guesses in product(alphabet, repeat=len(interior)):
        labels = terminal_colors | dict(zip(interior, guesses))
        if all(components(graph, (v for v in graph if labels[v] == state)) == 1
               for state in required):
            return True
    return False


def flood(graph, spans):
    labels = {v: state for state, vertices in spans.items() for v in vertices}
    queue = deque(labels)
    while queue:
        vertex = queue.popleft()
        for neighbor in graph[vertex] - labels.keys():
            labels[neighbor] = labels[vertex]
            queue.append(neighbor)
    return labels


def assess_character(graph, observation):
    terminal_colors = dict(enumerate(observation))
    states = set(observation)
    spans = {state: span(graph, {v for v, c in terminal_colors.items() if c == state})
             for state in states}
    tests = []
    for first, second in combinations(states, 2):
        pair_labels = {v: 0 if c == first else 1 if c == second else 2
                       for v, c in terminal_colors.items()}
        pair_connected = can_extend(graph, pair_labels, {0, 1}, range(3))
        assert pair_connected == spans[first].isdisjoint(spans[second])
        tests.append(pair_connected)
    assert all(tests) == can_extend(graph, terminal_colors, states, states)
    if all(tests):
        labels = flood(graph, spans)
        assert all(labels[v] == c for v, c in terminal_colors.items())
        for state in states:
            assert components(graph, (v for v in graph if labels[v] == state)) == 1


def main():
    for budget in range(2, 6):
        width, parent, markers = scaffold(budget)
        graph = graph_from_edges((child, p) for child, p in parent.items() if p is not None)
        for bit in range(width):
            for state in (0, 1):
                assert components(graph, (v for v in graph if (v >> bit) & 1 == state)) == budget
        for first, second in combinations(markers, 2):
            assert (first ^ second).bit_count() >= 2 * budget
    for leaves in range(3, 6):
        for edges in topologies(leaves):
            graph = graph_from_edges(edges)
            for observation in product(range(3), repeat=leaves):
                assess_character(graph, observation)
    print("Graph traversal confirms the scaffold caps, pairwise span tests and reconstructed states.")


if __name__ == "__main__":
    main()
