"""Exact integer checks of pair-HMM summaries, detours and separation."""

from functools import lru_cache
from itertools import product
from random import Random


STEPS = {"M": (1, 1), "I": (0, 1), "D": (1, 0)}
MOVE_ORDER = {move: index for index, move in enumerate(STEPS)}
TRANSITIONS = tuple(p + q for p, q in product(STEPS, repeat=2) if p + q != "DD")


def plus(first, second):
    return tuple(a + b for a, b in zip(first, second))


def difference(first, second):
    return tuple(a - b for a, b in zip(first, second))


def cost(weight, vector):
    return sum(a * b for a, b in zip(weight, vector))


class AlignmentGraph:
    """States store (prefix length of x, prefix length of y, last move)."""

    def __init__(self, x, y, alphabet_size):
        self.zero = (0,) * (alphabet_size ** 2 + len(TRANSITIONS))
        self.source = (0, 0, "start")
        self.sink = (len(x), len(y), "end")
        self.arcs = {self.source: []}
        for i, j, state in product(range(len(x) + 1), range(len(y) + 1), STEPS):
            dx, dy = STEPS[state]
            if i >= dx and j >= dy:
                self.arcs[i, j, state] = []
        self.arcs[self.sink] = []
        for u, edges in self.arcs.items():
            i, j, prev = u
            if u == self.sink:
                continue
            if i == len(x) and j == len(y):
                edges.append((self.sink, self.zero))
                continue
            for step, (dx, dy) in STEPS.items():
                v = i + dx, j + dy, step
                if v not in self.arcs:
                    continue
                label = list(self.zero)
                if step == "M":
                    label[x[i] * alphabet_size + y[j]] = 1
                if prev != "start" and prev + step in TRANSITIONS:
                    label[alphabet_size ** 2 + TRANSITIONS.index(prev + step)] = 1
                edges.append((v, tuple(label)))

    def two_best(self, weight):
        """Keep two distinct projected vectors and one path per vector."""
        best = {u: {} for u in self.arcs}
        best[self.source][self.zero] = None
        for u, edges in self.arcs.items():
            keep = sorted(best[u], key=lambda v: (cost(weight, v), v))[:2]
            best[u] = {v: best[u][v] for v in keep}
            for v, delta in edges:
                for summary in keep:
                    path = best[u][summary]
                    if v != self.sink:
                        path = v[2], path
                    best[v][plus(summary, delta)] = path
        return {summary: self.decode(path) for summary, path in best[self.sink].items()}

    @staticmethod
    def decode(pointer):
        moves = []
        while pointer is not None:
            move, pointer = pointer
            moves.append(move)
        return tuple(reversed(moves))

    def violating_rival(self, chosen_summary, weight):
        """Return a distinct-summary path violating the unit margin, if any."""
        best = self.two_best(weight)
        rivals = [v for v in best if v != chosen_summary]
        if not rivals:
            return None
        least = min(rivals, key=lambda v: (cost(weight, v), v))
        if cost(weight, difference(least, chosen_summary)) < 1:
            return least, best[least]
        return None

    def augmented_rival_cost(self, chosen_summary, weight):
        """Compute the minimum path potential for every forbidden sink."""
        rival = None
        for coordinate, chosen_count in enumerate(chosen_summary):
            dist = {u: {} for u in self.arcs}
            dist[self.source][0] = 0
            for u, edges in self.arcs.items():
                for v, delta in edges:
                    move_cost = cost(weight, delta)
                    for count, prefix_cost in dist[u].items():
                        new_count = count + delta[coordinate]
                        new_cost = prefix_cost + move_cost
                        old_cost = dist[v].get(new_count)
                        if old_cost is None or new_cost < old_cost:
                            dist[v][new_count] = new_cost
            for count, value in dist[self.sink].items():
                if count != chosen_count and (rival is None or value < rival):
                    rival = value
        return rival

    def trace(self, path):
        """Return the path's successive vertices and prefix count sums."""
        vertex, prefix = self.source, self.zero
        trace = {vertex: prefix}
        for next_state in path + ("end",):
            vertex, delta = next(
                (v, d) for v, d in self.arcs[vertex] if v[2] == next_state)
            prefix = plus(prefix, delta)
            trace[vertex] = prefix
        return trace

    def detours_against(self, proposed, rival):
        return [delta for delta, _ in self.marked_detours(proposed, rival) if delta != self.zero]

    def marked_detours(self, proposed, rival):
        chosen_trace, rival_trace = self.trace(proposed), self.trace(rival)
        chosen_index = {node: index for index, node in enumerate(chosen_trace)}
        rival_index = {node: index for index, node in enumerate(rival_trace)}
        shared = [node for node in chosen_trace if node in rival_trace]
        result = []
        for u, v in zip(shared, shared[1:]):
            chosen_delta = difference(chosen_trace[v], chosen_trace[u])
            rival_delta = difference(rival_trace[v], rival_trace[u])
            detour = difference(rival_delta, chosen_delta)
            chosen_piece = proposed[chosen_index[u]:chosen_index[v]]
            rival_piece = rival[rival_index[u]:rival_index[v]]
            if chosen_piece == rival_piece:
                continue
            result.append((detour, path_order(rival_piece) < path_order(chosen_piece)))
        return result


def path_order(path):
    return tuple(MOVE_ORDER[move] for move in path)


@lru_cache(None)
def alignments(n, m):
    if n == 0 and m == 0:
        return ((),)
    return tuple((step,) + tail for step, (dx, dy) in STEPS.items()
                 if n >= dx and m >= dy for tail in alignments(n - dx, m - dy))


def full_counts(x, y, h, alphabet_size):
    """Count the complete Eq. (4) monomial by consuming paired columns."""
    pairs = [0] * (alphabet_size ** 2)
    deletions = [0] * alphabet_size
    insertions = [0] * alphabet_size
    i = j = 0
    for step in h:
        if step == "M":
            pairs[x[i] * alphabet_size + y[j]] += 1
        elif step == "D":
            deletions[x[i]] += 1
        else:
            insertions[y[j]] += 1
        dx, dy = STEPS[step]
        i, j = i + dx, j + dy
    edges = [a + b for a, b in zip(h, h[1:])]
    retained = tuple(pairs + [edges.count(s) for s in TRANSITIONS])
    erased = tuple(deletions + insertions + [edges.count("DD")])
    return retained, erased


def check_one_by_one(alphabet_size):
    observations = list(product(range(alphabet_size), repeat=2))
    if len(observations) > 4:
        raise ValueError("This finite check enumerates at most four observations.")
    options = (("M",), ("I", "D"), ("D", "I"))
    id_order, di_order = options[1:]
    count = 0
    for paths in product(options, repeat=len(observations)):
        if id_order in paths and di_order in paths:
            first = observations[paths.index(id_order)]
            second = observations[paths.index(di_order)]
            g = AlignmentGraph((first[0],), (first[1],), alphabet_size)
            h = AlignmentGraph((second[0],), (second[1],), alphabet_size)
            first_detour, = g.detours_against(id_order, di_order)
            second_detour, = h.detours_against(di_order, id_order)
            assert plus(first_detour, second_detour) == g.zero
        else:
            weight = [-1 if h == options[0] else 1 for h in paths]
            weight += [0] * len(TRANSITIONS)
            losing = "DI" if id_order in paths else "ID"
            weight[alphabet_size ** 2 + TRANSITIONS.index(losing)] = 1
            for (a, b), chosen in zip(observations, paths):
                graph = AlignmentGraph((a,), (b,), alphabet_size)
                summary = tuple(graph.trace(chosen).values())[-1]
                assert graph.violating_rival(summary, weight) is None
            count += 1
    assert count == 2 ** (alphabet_size ** 2 + 1) - 1
    return count


def main():
    rng = Random(20261202)
    separation_queries = detour_checks = tie_checks = 0
    for n, m in product(range(4), repeat=2):
        for x, y in product(product(range(2), repeat=n), product(range(2), repeat=m)):
            graph = AlignmentGraph(x, y, 2)
            paths = alignments(n, m)
            features = {}
            all_edges = {}
            for path in paths:
                summary, dropped = full_counts(x, y, path, 2)
                assert tuple(graph.trace(path).values())[-1] == summary
                features[path] = summary
                if summary in all_edges:
                    assert all_edges[summary] == dropped
                    tie_checks += 1
                all_edges[summary] = dropped
            chosen = rng.choice(paths)
            detours = []
            marked_detours = []
            for rival in paths:
                deltas = graph.detours_against(chosen, rival)
                total = graph.zero
                for d in deltas:
                    total = plus(total, d)
                assert total == difference(features[rival], features[chosen])
                detours.extend(deltas)
                marked_detours.extend(graph.marked_detours(chosen, rival))
                detour_checks += 1
            for sample in range(7):
                weight = tuple(rng.randrange(-3, 4) if sample else 0 for _ in graph.zero)
                expected = sorted(all_edges, key=lambda v: (cost(weight, v), v))
                actual = graph.two_best(weight)
                assert list(actual) == expected[:2]
                for vector, path in actual.items():
                    assert features[path] == vector
                alternative = [v for v in expected if v != features[chosen]]
                if sample < 2:
                    augmented = graph.augmented_rival_cost(features[chosen], weight)
                    assert augmented == (cost(weight, alternative[0]) if alternative else None)
                gap = None if not alternative else cost(weight, difference(alternative[0], features[chosen]))
                assert (graph.violating_rival(features[chosen], weight) is None) == (gap is None or gap >= 1)
                assert all(cost(weight, delta) > 0 for delta in detours) == (gap is None or gap > 0)
                local_lex = all(cost(weight, delta) >= int(marked)
                                for delta, marked in marked_detours)
                global_lex = chosen == min(paths, key=lambda h: (
                    cost(weight, features[h]), path_order(h)))
                assert local_lex == global_lex
                separation_queries += 1
    assert tie_checks > 0
    maps = check_one_by_one(1) + check_one_by_one(2)
    print(f"Checked {detour_checks:,} detour decompositions, {separation_queries:,} separation queries, "
          f"{tie_checks:,} tied summaries, and all one-letter maps (of which {maps} are realizable)")


if __name__ == "__main__":
    main()
