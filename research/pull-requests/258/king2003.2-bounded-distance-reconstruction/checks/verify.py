#!/usr/bin/env python3
"""Exact, independent checks of the bounded-distance reconstruction argument.

Only Python's standard library is used.  Trees are literal weighted adjacency
lists; all lengths and calculations use Fraction.  The reconstruction pipeline
can access the source tree only through a genuinely truncated distance oracle.

This is a small-instance mathematical checker, not the optimized implementation
in the running-time theorem.  In particular, its center reconstruction repeatedly
rescans the certificates in King--Zhang--Zhou (2003), Section 5.1, and its bucket
reconstructor is a transparent quadratic additive-distance insertion routine.
The O(m^2) and O(b log b) optimized subroutines remain cited background.

Run from any directory: python checks/verify.py
The generated verification.json records actual checks and their limitations.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json
import random


class Tree:
    def __init__(self):
        self.adj = {}

    def add(self, u, v, w):
        w = F(w)
        assert u != v and w > 0 and v not in self.adj.get(u, {})
        self.adj.setdefault(u, {})[v] = w
        self.adj.setdefault(v, {})[u] = w

    def remove(self, u, v):
        del self.adj[u][v]
        del self.adj[v][u]

    def edges(self):
        return [(u, v, w) for u in sorted(self.adj)
                for v, w in sorted(self.adj[u].items()) if u < v]

    def distances(self, source):
        result = {source: F(0)}
        todo = [source]
        for u in todo:
            for v, w in self.adj[u].items():
                if v not in result:
                    result[v] = result[u] + w
                    todo.append(v)
        return result

    def path(self, source, target):
        parent = {source: None}
        todo = [source]
        for u in todo:
            if u == target:
                break
            for v in self.adj[u]:
                if v not in parent:
                    parent[v] = u
                    todo.append(v)
        assert target in parent
        result = [target]
        while result[-1] != source:
            result.append(parent[result[-1]])
        return list(reversed(result))

    def point(self, source, target, distance):
        """Canonical vertex or oriented-edge coordinate on a known tree."""
        distance = F(distance)
        assert distance >= 0
        if distance == 0:
            return ("vertex", source)
        path = self.path(source, target)
        for u, v in zip(path, path[1:]):
            w = self.adj[u][v]
            if distance == w:
                return ("vertex", v)
            if distance < w:
                return ("edge", u, v, distance) if u < v else (
                    "edge", v, u, w - distance)
            distance -= w
        raise AssertionError("Coordinate is outside its path")

    def distance_to_point(self, leaf, point):
        ds = self.distances(leaf)
        if point[0] == "vertex":
            return ds[point[1]]
        _, u, v, offset = point
        w = self.adj[u][v]
        return min(ds[u] + offset, ds[v] + w - offset)

    def validate(self, leaves):
        leaves = set(leaves)
        assert len(self.edges()) == len(self.adj) - 1
        assert len(self.distances(next(iter(self.adj)))) == len(self.adj)
        assert {v for v in self.adj if len(self.adj[v]) == 1} == leaves
        assert all(len(ns) == (1 if v in leaves else 3)
                   for v, ns in self.adj.items())
        assert all(w > 0 for _, _, w in self.edges())


class NodeIds:
    def __init__(self):
        self.next = -1

    def fresh(self):
        value = self.next
        self.next -= 1
        return value


def attach(tree, leaf, point, height, ids):
    assert height > 0 and point[0] == "edge"
    _, u, v, offset = point
    w = tree.adj[u][v]
    assert 0 < offset < w
    p = ids.fresh()
    tree.remove(u, v)
    tree.add(u, p, offset)
    tree.add(p, v, w - offset)
    tree.add(p, leaf, height)


def directed_leaves(tree, u, v, leaves):
    visited = {u, v}
    todo = [v]
    for x in todo:
        for y in tree.adj[x]:
            if y not in visited:
                visited.add(y)
                todo.append(y)
    return set(todo) & set(leaves)


def edge_depth(tree, leaves):
    distances = {v: tree.distances(v) for v in tree.adj}
    return max(min(distances[u][x] for x in directed_leaves(tree, u, v, leaves))
               for a, b, _ in tree.edges() for u, v in [(a, b), (b, a)])


def induced_tree(tree, centers):
    """Ground-truth restriction, used only by the independent assertions."""
    centers = list(centers)
    assert len(centers) >= 2
    edges = set()
    for c in centers[1:]:
        path = tree.path(centers[0], c)
        edges.update(tuple(sorted((u, v))) for u, v in zip(path, path[1:]))
    out = Tree()
    for u, v in sorted(edges):
        out.add(u, v, tree.adj[u][v])
    unsuppressed_vertices = set(out.adj)
    while True:
        suppress = next((v for v, ns in out.adj.items()
                         if v not in centers and len(ns) == 2), None)
        if suppress is None:
            break
        u, v = list(out.adj[suppress])
        weight = out.adj[suppress][u] + out.adj[suppress][v]
        out.remove(u, suppress)
        out.remove(v, suppress)
        del out.adj[suppress]
        out.add(u, v, weight)
    out.validate(centers)
    return out, unsuppressed_vertices


def split_signature(tree, leaves):
    leaves = sorted(leaves)
    whole = set(leaves)
    result = {}
    for u, v, w in tree.edges():
        side = directed_leaves(tree, u, v, leaves)
        left = tuple(sorted(side))
        right = tuple(sorted(whole - side))
        key = min(left, right)
        assert key not in result
        result[key] = w
    return result


class TruncatedOracle:
    """The reconstruction code receives query(), never the distance table."""
    def __init__(self, tree, leaves, tau):
        self._distances = {x: tree.distances(x) for x in leaves}
        self.tau = tau
        self.calls = Counter()
        self.undefined = 0

    def query(self, a, b):
        self.calls[tuple(sorted((a, b)))] += 1
        value = self._distances[a][b]
        if value <= self.tau:
            return value
        self.undefined += 1
        return None


def greedy_centers(leaves, radius, query):
    centers = []
    assigned = {}
    for s in leaves:
        for c in centers:
            value = query(s, c)
            if value is not None and value <= radius:
                assigned[s] = c
                break
        else:
            centers.append(s)
            assigned[s] = s
    augmented = len(centers) == 1
    if augmented:
        extra = next(s for s in leaves if s != centers[0])
        centers.append(extra)
        assigned[extra] = extra
    return centers, assigned, augmented


def bounded_center_reconstruction(labels, query, ids):
    """Rescan version of KZZ Section 5.1, using only finite oracle answers.

    Each admissible three-point certificate places an uninserted leaf in the
    interior of a current edge.  KZZ prioritizes internal edges; on pendant
    edges it chooses the closest attachment to the internal endpoint, then
    the shortest pendant height.  Rescanning all certificates is deliberately
    simple and does not implement their optimized O(m^2) data structures.
    """
    labels = list(labels)
    data = {}
    for a, b in combinations(labels, 2):
        data[a, b] = data[b, a] = query(a, b)
    finite = [(d, a, b) for (a, b), d in data.items() if a < b and d is not None]
    assert finite, "No finite center pair at the promised threshold"
    length, a, b = min(finite)
    out = Tree()
    out.add(a, b, length)
    done = {a, b}
    while len(done) < len(labels):
        candidates = {}
        for s in labels:
            if s in done:
                continue
            for a, b in combinations(sorted(done), 2):
                da, db = data[s, a], data[s, b]
                if da is None or db is None:
                    continue
                dab = out.distances(a)[b]
                height = (da + db - dab) / 2
                point = out.point(a, b, da - height)
                if point[0] == "edge":
                    assert height > 0
                    candidate = (point, height)
                    if s in candidates:
                        assert candidates[s] == candidate
                    candidates[s] = candidate
        assert candidates, "KZZ insertion certificates stalled"
        ranked = []
        for s, (point, height) in candidates.items():
            _, u, v, offset = point
            both_leaves = len(out.adj[u]) == len(out.adj[v]) == 1
            both_internal = len(out.adj[u]) > 1 and len(out.adj[v]) > 1
            if both_leaves or both_internal:
                # Pick an edge first, then its minimum height, as in KZZ.
                rank = (0, u, v, F(0), height, s)
            else:
                from_internal = offset if len(out.adj[u]) > 1 else out.adj[u][v] - offset
                rank = (1, u, v, from_internal, height, s)
            ranked.append((rank, s, point, height))
        _, s, point, height = min(ranked)
        attach(out, s, point, height, ids)
        done.add(s)
    out.validate(labels)
    return out


def full_distance_reconstruction(labels, query, ids):
    """Quadratic exact additive insertion; used only for the small buckets."""
    labels = list(labels)
    assert len(labels) >= 2
    out = Tree()
    cache = {}

    def distance(a, b):
        key = tuple(sorted((a, b)))
        if key not in cache:
            value = query(a, b)
            assert value is not None
            cache[key] = value
        return cache[key]

    a, b = labels[:2]
    out.add(a, b, distance(a, b))
    done = [a, b]
    for s in labels[2:]:
        c = done[0]
        dc = distance(s, c)
        options = []
        for x in done[1:]:
            height = (dc + distance(s, x) - out.distances(c)[x]) / 2
            options.append((height, x))
        height, x = min(options)
        point = out.point(c, x, dc - height)
        attach(out, s, point, height, ids)
        done.append(s)
    out.validate(labels)
    return out


def complete_from_centers(leaves, centers, assigned, skeleton, radius, query, ids):
    """The new projection-and-bucket stage, with no access to the source tree."""
    distances = {c: skeleton.distances(c) for c in centers}
    projections = {}
    buckets = defaultdict(list)
    ties = 0
    for s in leaves:
        if s in centers:
            continue
        c = assigned[s]
        row = {x: query(s, x) for x in centers}
        assert row[c] is not None and row[c] <= radius
        options = []
        for x in centers:
            if x == c or row[x] is None:
                continue
            height = (row[c] + row[x] - distances[c][x]) / 2
            options.append((height, x))
        assert options
        height = min(h for h, _ in options)
        minimizers = [x for h, x in options if h == height]
        points = [skeleton.point(c, x, row[c] - height) for x in minimizers]
        assert len(set(points)) == 1
        point = points[0]
        assert point[0] == "edge" and 0 < height <= radius
        ties += len(minimizers) > 1
        projections[s] = (point, height)
        buckets[point].append(s)

    # Subdivide each skeleton edge once, in sorted coordinate order.
    by_edge = defaultdict(list)
    for point in buckets:
        _, u, v, offset = point
        by_edge[u, v].append((offset, point))
    attachments = {}
    for (u, v), entries in by_edge.items():
        weight = skeleton.adj[u][v]
        skeleton.remove(u, v)
        previous, previous_offset = u, F(0)
        for offset, point in sorted(entries):
            p = ids.fresh()
            skeleton.add(previous, p, offset - previous_offset)
            attachments[point] = p
            previous, previous_offset = p, offset
        skeleton.add(previous, v, weight - previous_offset)

    bucket_sizes = []
    for index, (point, members) in enumerate(sorted(buckets.items())):
        virtual = 1000000 + index

        def local_query(a, b):
            if a == virtual:
                return projections[b][1]
            if b == virtual:
                return projections[a][1]
            value = query(a, b)
            assert value is not None and value <= 2 * radius
            return value

        local = full_distance_reconstruction([virtual] + sorted(members), local_query, ids)
        attachment = attachments[point]
        for u, v, w in local.edges():
            skeleton.add(attachment if u == virtual else u,
                         attachment if v == virtual else v, w)
        bucket_sizes.append(len(members))
    skeleton.validate(leaves)
    return skeleton, projections, bucket_sizes, ties


def generated_tree(n, seed, mode):
    """Literal edge subdivision; modes include long edges and noninteger lengths."""
    rng = random.Random(seed)
    out = Tree()
    if n == 2:
        out.add(0, 1, 1)
    else:
        for i in range(3):
            out.add(i, n, 1)
        for i in range(3, n):
            u, v, _ = rng.choice(out.edges())
            out.remove(u, v)
            p = n + i - 2
            out.add(u, p, 1)
            out.add(v, p, 1)
            out.add(i, p, 1)
    edges = out.edges()
    for index, (u, v, _) in enumerate(edges):
        if mode == "unit":
            w = F(1)
        elif mode == "rational":
            w = rng.choice([F(1), F(3, 2), F(7, 3), F(4), F(11, 2)])
        else:
            # One edge much longer than the radius in some tests, short twigs elsewhere.
            w = F(31) if index == len(edges) // 2 else rng.choice([F(1), F(1), F(3, 2)])
        out.adj[u][v] = out.adj[v][u] = w
    out.validate(range(n))
    return out


def quartet_blob_tree(height, pairing):
    """Four actual complete binary blobs on fixed labels; every edge is unit."""
    width = 2 ** height
    tree = Tree()
    next_id = 4 * width

    def fresh():
        nonlocal next_id
        value = next_id
        next_id += 1
        return value

    def blob(block, depth, address):
        if depth == height:
            return block * width + address
        root = fresh()
        for bit in (0, 1):
            child = blob(block, depth + 1, 2 * address + bit)
            tree.add(root, child, 1)
        return root

    left, right = fresh(), fresh()
    tree.add(left, right, 1)
    for endpoint, blocks in zip((left, right), pairing):
        for block in blocks:
            tree.add(endpoint, blob(block, 0, 0), 1)
    tree.validate(range(4 * width))
    assert all(weight == 1 for _, _, weight in tree.edges())
    return tree


def check_lower_bound(counts):
    pairings = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    for height in range(6):
        width = 2 ** height
        leaves = list(range(4 * width))
        signatures, answers = [], []
        for pairing in pairings:
            tree = quartet_blob_tree(height, pairing)
            assert edge_depth(tree, leaves) == height + 2
            side = {block: side for side, blocks in enumerate(pairing) for block in blocks}
            ds = {leaf: tree.distances(leaf) for leaf in leaves}
            for a, b in combinations(leaves, 2):
                block_a, address_a = divmod(a, width)
                block_b, address_b = divmod(b, width)
                if block_a == block_b:
                    # Highest differing bit locates the least common ancestor.
                    expected = 2 * (address_a ^ address_b).bit_length()
                else:
                    expected = 2 * height + 2 + (side[block_a] != side[block_b])
                assert ds[a][b] == expected
                counts["lower_bound_distance_formula_pairs"] += 1
            cutoff = F(2 * height) + F(3, 2)
            answers.append(tuple(ds[a][b] if ds[a][b] <= cutoff else None
                                 for a, b in combinations(leaves, 2)))
            signatures.append(split_signature(tree, leaves))
            counts["lower_bound_actual_trees"] += 1
        assert answers[0] == answers[1] == answers[2]
        assert all(signatures[i] != signatures[j] for i, j in combinations(range(3), 2))
        counts["lower_bound_indistinguishable_triples"] += 1


def main():
    counts = Counter()
    max_bucket = 0
    largest_depth_excess_ratio = F(0)
    modes = ["unit", "rational", "long_edge"]

    # Independent finite restrictions, including covers that are not greedy nets.
    for n in range(3, 9):
        for mode in ["unit", "long_edge"]:
            tree = generated_tree(n, 1900 + n, mode)
            leaves = list(range(n))
            ds = {s: tree.distances(s) for s in leaves}
            g = edge_depth(tree, leaves)
            for size in range(2, n + 1):
                for centers in combinations(leaves, size):
                    radius = max(min(ds[s][c] for c in centers) for s in leaves)
                    restricted, _ = induced_tree(tree, centers)
                    gc = edge_depth(restricted, centers)
                    assert gc <= g + 2 * radius
                    if radius:
                        largest_depth_excess_ratio = max(
                            largest_depth_excess_ratio, (gc - g) / radius)
                    counts["arbitrary_center_restrictions"] += 1

    for n in [2, 3, 4, 5, 7, 10, 14, 20]:
        for seed in [1901, 7331]:
            for mode in modes:
                tree = generated_tree(n, seed + n, mode)
                leaves = list(range(n))
                ds = {s: tree.distances(s) for s in leaves}
                g = edge_depth(tree, leaves)
                weight = sum(w for _, _, w in tree.edges())
                radii = sorted({F(1, 4), F(2), F(3), g / 8, g / 4, g / 3, 3 * weight})
                for radius in radii:
                    tau = 2 * g + 4 * radius
                    oracle = TruncatedOracle(tree, leaves, tau)
                    centers, assigned, augmented = greedy_centers(leaves, radius, oracle.query)
                    counts["single_center_augmentations"] += augmented
                    assert len(centers) <= 2 + 2 * weight / radius
                    assert all(ds[s][assigned[s]] <= radius for s in leaves)
                    if not augmented:
                        assert all(ds[a][b] > radius for a, b in combinations(centers, 2))
                    truth, original_skeleton_vertices = induced_tree(tree, centers)
                    gc = edge_depth(truth, centers)
                    assert gc <= g + 2 * radius and 2 * gc <= tau
                    ids = NodeIds()
                    skeleton = bounded_center_reconstruction(centers, oracle.query, ids)
                    assert split_signature(skeleton, centers) == split_signature(truth, centers)
                    # Keep immutable center geometry for independent projection checks.
                    geometry = Tree()
                    for u, v, w in skeleton.edges():
                        geometry.add(u, v, w)
                    result, projections, sizes, ties = complete_from_centers(
                        leaves, centers, assigned, skeleton, radius, oracle.query, ids)
                    true_buckets = defaultdict(list)
                    for s, (point, height) in projections.items():
                        ground_height = min(ds[s][v] for v in original_skeleton_vertices)
                        nearest = [v for v in original_skeleton_vertices if ds[s][v] == ground_height]
                        assert len(nearest) == 1 and height == ground_height
                        p = nearest[0]
                        assert len(tree.adj[p]) == 3 and p not in truth.adj
                        assert all(geometry.distance_to_point(c, point) == ds[c][p] for c in centers)
                        true_buckets[p].append(s)
                        counts["exact_projection_checks"] += 1
                    assert sorted(map(len, true_buckets.values())) == sorted(sizes)
                    for p, members in true_buckets.items():
                        off_neighbors = [v for v in tree.adj[p] if v not in original_skeleton_vertices]
                        assert len(off_neighbors) == 1
                        assert directed_leaves(tree, p, off_neighbors[0], leaves) == set(members)
                        for a, b in combinations(members, 2):
                            assert ds[a][b] <= 2 * radius <= tau
                            counts["bucket_diameter_pairs"] += 1
                    assert split_signature(result, leaves) == split_signature(tree, leaves)
                    assert all(result.distances(a)[b] == ds[a][b] for a, b in combinations(leaves, 2))
                    counts["complete_reconstructions"] += 1
                    counts["center_skeleton_reconstructions"] += 1
                    counts["projection_ties"] += ties
                    counts["buckets_reconstructed"] += len(sizes)
                    counts["singleton_buckets"] += sizes.count(1)
                    counts["undefined_oracle_answers"] += oracle.undefined
                    counts["thresholds_below_four_g"] += tau < 4 * g
                    counts["thresholds_equal_three_g"] += tau == 3 * g
                    if sizes:
                        max_bucket = max(max_bucket, max(sizes))

    check_lower_bound(counts)

    assert all(counts[key] > 0 for key in [
        "single_center_augmentations", "exact_projection_checks", "projection_ties",
        "singleton_buckets", "undefined_oracle_answers", "thresholds_equal_three_g"])
    report = {
        "status": "passed",
        "arithmetic": "exact Python Fraction throughout",
        "source_trees": "literal binary weighted adjacency lists; all edge lengths at least 1",
        "tested_leaf_counts": [2, 3, 4, 5, 7, 10, 14, 20],
        "weight_families": modes,
        "counts": dict(sorted(counts.items())),
        "largest_bucket": max_bucket,
        "largest_observed_induced_depth_excess_over_radius": str(largest_depth_excess_ratio),
        "lower_bound_heights": list(range(6)),
        "lower_bound_test": "three actual unit-edge quartet-blob trees per height; exact path formula, directed edge-depth h+2, distinct weighted splits and identical truncated tables below 2h+2",
        "recovery_test": "both all leaf distances and every weighted edge split agree exactly",
        "oracle_boundary": "reconstruction functions receive truncated queries, never the source graph or complete distance table",
        "runtime_boundary": "small-instance checker only; center certificate rescans and quadratic bucket insertion do not implement the cited optimized runtime",
        "proof_boundary": "finite exact tests support but do not prove the arbitrary-tree theorem",
        "lean_compiled": False,
        "comparator_executed": False,
    }
    destination = Path(__file__).with_name("verification.json")
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
