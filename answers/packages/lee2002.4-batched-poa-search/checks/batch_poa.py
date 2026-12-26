"""Batch exact local affine alignment to prealigned protein-family graphs."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Graph:
    """Vertex score vectors and predecessor lists in topological order."""

    scores: tuple
    pred: tuple

    def work_size(self):
        return len(self.pred) + sum(map(len, self.pred))

    def reverse(self):
        size = len(self.pred)
        pred = [[] for _ in self.pred]
        for vertex, parents in enumerate(self.pred):
            for parent in parents:
                pred[size - 1 - parent].append(size - 1 - vertex)
        return Graph(self.scores[::-1], tuple(tuple(sorted(group)) for group in pred))


@dataclass(frozen=True)
class Batch:
    graph: Graph
    projections: tuple
    representatives: tuple
    predecessor_lifts: tuple
    postings: tuple
    posting_by_class: tuple

    def lift(self, family, quotient_path, end_vertex=None):
        """Lift a nonempty quotient path into one original family graph."""
        if not quotient_path:
            return ()
        if end_vertex is None:
            end_vertex = self.representatives[family][quotient_path[-1]]
        if self.projections[family][end_vertex] != quotient_path[-1]:
            raise ValueError("The endpoint must project to the last quotient vertex")
        path = [end_vertex]
        for parent_class in reversed(quotient_path[:-1]):
            path.append(self.predecessor_lifts[family][path[-1]][parent_class])
        return tuple(reversed(path))


def quotient(graphs):
    interned = {}
    scores = []
    predecessors = []
    projections = []
    all_representatives = []
    all_lifts = []
    for graph in graphs:
        vertex_to_class = []
        representatives = {}
        lifts = []
        for v, (profile, parents) in enumerate(zip(graph.scores, graph.pred)):
            parent_representatives = {}
            for u in parents:
                parent_representatives.setdefault(vertex_to_class[u], u)
            parent_classes = tuple(sorted(parent_representatives))
            signature = (profile, parent_classes)
            class_id = interned.get(signature)
            if class_id is None:
                class_id = len(scores)
                interned[signature] = class_id
                scores.append(profile)
                predecessors.append(parent_classes)
            vertex_to_class.append(class_id)
            representatives.setdefault(class_id, v)
            lifts.append(parent_representatives)
        projections.append(tuple(vertex_to_class))
        all_representatives.append(representatives)
        all_lifts.append(tuple(lifts))
    postings = [[] for _ in scores]
    for family, representatives in enumerate(all_representatives):
        for class_id in representatives:
            postings[class_id].append(family)
    index_by_list = {}
    posting_groups = []
    posting_by_class = []
    for families in postings:
        family_list = tuple(families)
        group = index_by_list.get(family_list)
        if group is None:
            group = len(posting_groups)
            index_by_list[family_list] = group
            posting_groups.append(family_list)
        posting_by_class.append(group)
    return Batch(
        Graph(tuple(scores), tuple(predecessors)),
        tuple(projections),
        tuple(all_representatives),
        tuple(all_lifts),
        tuple(posting_groups),
        tuple(posting_by_class),
    )


def local_best_by_endpoint(graph, query, gaps):
    if not graph.pred:
        return ()
    open_i, extend_i, open_d, extend_d = gaps
    previous = [(0, 0, 0)] * len(graph.pred)
    best = [0] * len(graph.pred)
    for letter in query:
        current = []
        for v, parents in enumerate(graph.pred):
            m, i, d = previous[v]
            match = max(
                0,
                graph.scores[v][letter]
                + max((max(previous[u]) for u in parents), default=0),
            )
            insertion = max(0, m - open_i, i - extend_i, d - open_i)
            deletion = max(
                0,
                max(
                    (
                        max(current[u][0] - open_d, current[u][1] - open_d,
                            current[u][2] - extend_d)
                        for u in parents
                    ),
                    default=0,
                ),
            )
            current.append((match, insertion, deletion))
            best[v] = max(best[v], match, insertion, deletion)
        previous = current
    return tuple(best)


def search(batch, query, gaps, threshold=None):
    """Return a family-score map. A positive threshold avoids irrelevant postings."""
    if threshold is not None and threshold < 1:
        raise ValueError("A selective threshold must be positive")
    result = {} if threshold is not None else dict.fromkeys(
        range(len(batch.projections)), 0
    )
    group_maxima = [0] * len(batch.postings)
    by_endpoint = local_best_by_endpoint(batch.graph, query, gaps)
    for group, score in zip(batch.posting_by_class, by_endpoint):
        group_maxima[group] = max(group_maxima[group], score)
    for families, score in zip(batch.postings, group_maxima):
        if threshold is None or score >= threshold:
            for family in families:
                result[family] = max(result.get(family, 0), score)
    return result


def identity_profiles(alphabet, match=2, mismatch=-1):
    return {
        letter: tuple(match if letter == other else mismatch for other in alphabet)
        for letter in alphabet
    }


def from_aligned_rows(rows, profiles):
    """Fuse identical symbols in a column and connect consecutive row residues."""
    n_cols = len(rows[0]) if rows else 0
    if any(len(row) != n_cols for row in rows):
        raise ValueError("Rows must come from one multiple alignment")
    scores = []
    pred = []
    previous = [None] * len(rows)
    for col in range(n_cols):
        column_nodes = {}
        for row_idx, row in enumerate(rows):
            label = row[col]
            if label in "-.":
                continue
            if label not in column_nodes:
                column_nodes[label] = len(scores)
                scores.append(profiles[label])
                pred.append(set())
            v = column_nodes[label]
            if previous[row_idx] is not None:
                pred[v].add(previous[row_idx])
            previous[row_idx] = v
    return Graph(tuple(scores), tuple(tuple(sorted(parents)) for parents in pred))
