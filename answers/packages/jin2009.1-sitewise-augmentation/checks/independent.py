"""Check the exact budget identity with independently enumerated undirected overlays."""

from itertools import combinations


def subsets(values):
    return [frozenset(group)
            for size in range(len(values) + 1)
            for group in combinations(values, size)]


def connected(topic, overlay):
    pending = list(topic)
    reached = {pending.pop()}
    while pending:
        step = {v for v in pending if any(tuple(sorted((v, u))) in overlay for u in reached)}
        if not step:
            return False
        reached.update(step)
        pending = [v for v in pending if v not in step]
    return True


def check_overlay_optima():
    vertices = list(range(4))
    hub = len(vertices)
    overlays = subsets(list(combinations(vertices + [hub], 2)))
    required = list(combinations(vertices, 2))
    topics = [topic for u, v in required for topic in ((u, v), (u, v, hub))]
    profile = [(len(overlay), {topic for topic in topics if connected(topic, overlay)})
               for overlay in overlays]
    for edges in subsets(required):
        selected_topics = {topic for u, v in edges for topic in ((u, v), (u, v, hub))}
        minimum = min(size for size, attained in profile if selected_topics <= attained)
        optimum_cover = min(len(cover) for cover in subsets(vertices)
                            if all(u in cover or v in cover for u, v in edges))
        assert minimum == len(edges) + optimum_cover

        for cover in subsets(vertices):
            if not all(u in cover or v in cover for u, v in edges):
                continue
            orientation = [hub, *sorted(cover), *sorted(set(vertices) - cover)]
            rank = {port: i for i, port in enumerate(orientation)}
            arcs = {(u, v) if rank[u] < rank[v] else (v, u) for u, v in edges}
            arcs.update((hub, u) for u in cover)
            assert all(rank[u] < rank[v] for u, v in arcs)
            for a, b in edges:
                u, v = (a, b) if rank[a] < rank[b] else (b, a)
                assert (u, v) in arcs and (hub, u) in arcs


if __name__ == "__main__":
    check_overlay_optima()
    print("Exhaustive undirected overlays agree with the exact budget identity")
