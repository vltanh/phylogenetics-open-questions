"""Exact small-cube oracle independent of the vertex-cover reduction."""
from itertools import combinations
from solver import radius_two_tree


def all_costs(d):
    n = 2**d
    neighbors = [sum(1 << (v ^ (1 << i)) for i in range(d)) for v in range(n)]
    costs = [n] * (1 << n)
    for mask in range(1, 1 << n):
        connected = frontier = mask & -mask
        while frontier:
            vertex = frontier & -frontier
            frontier ^= vertex
            found = neighbors[vertex.bit_length() - 1] & mask & ~connected
            frontier |= found
            connected |= found
        if connected == mask:
            costs[mask] = mask.bit_count() - 1
    for v in range(n):
        for mask in range(1 << n):
            if not mask & (1 << v):
                costs[mask] = min(costs[mask], costs[mask | (1 << v)])
    return costs


if __name__ == '__main__':
    count = 0
    graph_cases = padding_cases = 0
    previous_costs = None
    for d in range(1, 5):
        costs = all_costs(d)
        candidates = [v for v in range(1, 2**d) if v.bit_count() <= 2]
        pairs = [x for x in candidates if x.bit_count() == 2]
        for k in range(len(pairs) + 1):
            for observed in combinations(pairs, k):
                mask = 1 + sum(1 << x for x in observed)
                cover = min(bits.bit_count() for bits in range(2**d)
                            if all(bits & edge for edge in observed))
                assert costs[mask] == len(observed) + cover
                graph_cases += 1
                fresh = 1 << (d - 1)
                if previous_costs is not None and not any(x & fresh for x in observed):
                    assert costs[mask | (1 << fresh)] == previous_costs[mask] + 1
                    padding_cases += 1
        for k in range(len(candidates) + 1):
            for subset in combinations(candidates, k):
                taxa = (0, *subset)
                mask = sum(1 << x for x in taxa)
                optimum = costs[mask]
                seen_bits = 0
                for x in taxa:
                    seen_bits |= x
                varying = seen_bits.bit_count()
                labels = {format(x, '0{}b'.format(d)) for x in taxa}
                edges = radius_two_tree(labels)
                reached = {next(iter(labels))}
                for _ in edges:
                    for x, y in edges:
                        assert (int(x, 2) ^ int(y, 2)).bit_count() == 1
                        if x in reached or y in reached:
                            reached.update((x, y))
                assert labels <= reached and len(reached) == len(edges) + 1
                assert optimum <= len(edges) <= varying + 2 * (optimum - varying)
                count += 1
        previous_costs = costs
    print(f"{graph_cases} graph reductions and {padding_cases} active-coordinate padding identities passed.")
    print(f"{count} terminal sets passed, including every centred instance in four dimensions.")
