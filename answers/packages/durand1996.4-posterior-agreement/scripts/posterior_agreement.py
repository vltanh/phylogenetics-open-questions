"""Complete jointly supported match and nonmatch calls into an ordinary alignment."""

from fractions import Fraction
from itertools import combinations


def pair(a, b):
    return (a, b) if a < b else (b, a)


def all_pairs(lengths):
    return (
        ((i, a), (j, b))
        for i, j in combinations(range(len(lengths)), 2)
        for a in range(lengths[i])
        for b in range(lengths[j])
    )


def matching_pairs(display):
    return {pair(a, b) for column in display for a, b in combinations(column, 2)}


def complete(lengths, positive, negative):
    """Return a display realizing all calls, or None for incompatible calls.

    Residues are (row, position) pairs with zero-based indices.
    """
    if any(length < 0 for length in lengths):
        raise ValueError("row lengths must be nonnegative")
    links = {
        (row, pos): []
        for row, length in enumerate(lengths)
        for pos in range(length)
    }
    for a, b in positive:
        if a not in links or b not in links or a[0] == b[0]:
            raise ValueError("match calls must connect indexed residues from distinct rows")
        links[a].append(b)
        links[b].append(a)

    component = {}
    columns = []
    for residue in links:
        if residue in component:
            continue
        label = len(columns)
        component[residue] = label
        members = [residue]
        rows = {residue[0]}
        for member in members:
            for neighbor in links[member]:
                if neighbor in component:
                    continue
                if neighbor[0] in rows:
                    return None
                rows.add(neighbor[0])
                component[neighbor] = label
                members.append(neighbor)
        columns.append(tuple(members))

    for a, b in negative:
        if a not in links or b not in links or a[0] == b[0]:
            raise ValueError("nonmatch calls must connect indexed residues from distinct rows")
        if component[a] == component[b]:
            return None

    edges = [[] for _ in columns]
    indegree = [0] * len(columns)
    for row, length in enumerate(lengths):
        for pos in range(length - 1):
            start = component[row, pos]
            end = component[row, pos + 1]
            edges[start].append(end)
            indegree[end] += 1
    order = [c for c, degree in enumerate(indegree) if degree == 0]
    for start in order:
        for end in edges[start]:
            indegree[end] -= 1
            if indegree[end] == 0:
                order.append(end)
    if len(order) < len(columns):
        return None
    return tuple(columns[label] for label in order)


def marginals(lengths, posterior):
    """Compute exact marginals of a weighted finite list of alignment draws."""
    weights = dict.fromkeys(all_pairs(lengths), Fraction(0))
    total = Fraction(0)
    for alignment, raw_mass in posterior:
        mass = Fraction(raw_mass)
        if mass < 0:
            raise ValueError("posterior masses must be nonnegative")
        expected_position = [0] * len(lengths)
        for column in alignment:
            rows = set()
            if not column:
                raise ValueError("empty alignment column")
            for row, pos in column:
                if (
                    not 0 <= row < len(lengths)
                    or row in rows
                    or pos != expected_position[row]
                    or pos >= lengths[row]
                ):
                    raise ValueError("posterior entries must be valid ordered displays")
                rows.add(row)
                expected_position[row] += 1
        if tuple(expected_position) != tuple(lengths):
            raise ValueError("each alignment must contain all residues")
        for edge in matching_pairs(alignment):
            weights[edge] += mass
        total += mass
    if not total:
        raise ValueError("posterior needs positive total mass")
    return {edge: weight / total for edge, weight in weights.items()}


def confident_decisions(probabilities, rows, alpha=None):
    """Return strict posterior calls with a failure cutoff at most one over rows."""
    if rows < 2:
        raise ValueError("at least two rows are needed")
    limit = Fraction(1, rows)
    alpha = limit if alpha is None else Fraction(alpha)
    if not 0 < alpha <= limit:
        raise ValueError("the cutoff must be positive and at most one over rows")
    positive = set()
    negative = set()
    for edge, value in probabilities.items():
        if not 0 <= value <= 1:
            raise ValueError("probabilities must lie in the unit interval")
        if value > 1 - alpha:
            positive.add(edge)
        if value < alpha:
            negative.add(edge)
    return positive, negative


if __name__ == "__main__":
    lengths = (1, 1, 1)
    common = (((0, 0), (1, 0)), ((2, 0),))
    separate = (((0, 0),), ((1, 0),), ((2, 0),))
    probs = marginals(lengths, [(common, 9), (separate, 1)])
    required, forbidden = confident_decisions(probs, 3, Fraction(1, 4))
    print("Required matches", sorted(required))
    print("Required nonmatches", sorted(forbidden))
    print("One feasible display", complete(lengths, required, forbidden))
