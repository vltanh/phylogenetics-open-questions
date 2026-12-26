"""Cross-check loan counts and contact frontiers by two finite enumerations."""
from itertools import combinations, product


def state_components(vertices, contacts):
    pieces = [{v} for v in vertices]
    for left, right in contacts:
        if left not in vertices or right not in vertices:
            continue
        i = next(i for i, part in enumerate(pieces) if left in part)
        j = next(i for i, part in enumerate(pieces) if right in part)
        if i != j:
            pieces[i] |= pieces[j]
            pieces.pop(j)
    return pieces


def component_scores(parent, pattern, contacts):
    n = len(parent)
    interior = sorted(set(parent))
    colors = [set(range(n)) - pattern, pattern]
    components = [state_components(group, contacts) for group in colors]
    colorings = [(0,) * len(interior), (1,) * len(interior)]
    for cut in range(1, len(interior)):
        coloring = (0,) * cut + (1,) * (len(interior) - cut)
        colorings += [coloring, tuple(1 - value for value in coloring)]
    scores = []
    for coloring in colorings:
        labels = dict(zip(interior, coloring))
        matches = [{leaf for leaf in group if labels[parent[leaf]] == state}
                   for state, group in enumerate(colors)]
        present = [state in coloring for state in (0, 1)]
        if all(
            all(match & part for part in pieces) if is_present else len(pieces) == 1
            for match, pieces, is_present in zip(matches, components, present)
        ):
            scores.append(n - sum(map(len, matches)) - present.count(False))
    return min(scores, default=None)


def directly_displayed(parent, contacts):
    n = len(parent)
    interior = sorted(set(parent))
    internal_edges = list(zip(interior, interior[1:]))
    displayed = []
    for choices in product(range(3), repeat=len(contacts)):
        modified = list(parent)
        used = set()
        for (left, right), state in zip(contacts, choices):
            if state == 0:
                continue
            donor, recipient = (left, right) if state == 1 else (right, left)
            if recipient in used:
                break
            used.add(recipient)
            modified[recipient] = donor
        else:
            def reaches_interior(leaf):
                seen = set()
                while leaf < n:
                    if leaf in seen:
                        return False
                    seen.add(leaf)
                    leaf = modified[leaf]
                return True

            if all(reaches_interior(x) for x in range(n)):
                displayed.append((len(used), list(enumerate(modified)) + internal_edges))
    return displayed


def direct_scores(parent, patterns, contacts):
    n = len(parent)
    interior = sorted(set(parent))
    colorings = [
        dict(zip(interior, colors)) for colors in product(range(2), repeat=len(interior))
    ]
    display = directly_displayed(parent, contacts)
    scores = []
    for pattern in patterns:
        fixed = {v: int(v in pattern) for v in range(n)}
        scores.append(min(
            (cost for cost, edges in display
             if any(sum((fixed | inside)[u] != (fixed | inside)[v] for u, v in edges) == 1
                    for inside in colorings)),
            default=None,
        ))
    return scores


def check_all(parent, patterns, max_contacts, expected):
    possible = list(combinations(range(len(parent)), 2))
    by_size = []
    checked = 0
    for size in range(max_contacts + 1):
        feasible = []
        for config in combinations(possible, size):
            scores = direct_scores(parent, patterns, config)
            assert scores == [component_scores(parent, pattern, config) for pattern in patterns]
            if None not in scores:
                feasible.append((config, scores))
            checked += 1
        by_size.append(feasible)
    assert [(len(values), min((sum(score) for _, score in values), default=None))
            for values in by_size] == expected
    return by_size, checked


def main():
    four_patterns = [{0, 2}, {0, 3}]
    four, n4 = check_all(
        [4, 4, 5, 5], four_patterns, 2, [(0, None), (0, None), (4, 2)],
    )
    assert any(all(loan == 1 for loan in scores) for _, scores in four[-1])
    star, _ = check_all(
        [4, 4, 4, 4], four_patterns + [{0, 1}], 3,
        [(0, None), (0, None), (0, None), (8, 3)],
    )
    assert all(scores == [1, 1, 1] for _, scores in star[-1])
    five, n5 = check_all(
        [5, 5, 6, 7, 7], [{1, 3}, {1, 2, 3}, {1, 4}, {1, 2, 4}], 4,
        [(0, None), (0, None), (0, None), (4, 6), (34, 4)],
    )
    assert (((0, 3), (0, 4), (1, 3), (1, 4)), [1, 1, 1, 1]) in five[4]
    six, n6 = check_all(
        [6, 6, 7, 8, 9, 9], [{1, 2, 3}, {2, 5}, {1, 2, 4, 5}], 3,
        [(0, None), (0, None), (1, 4), (25, 3)],
    )
    assert six[2] == [(((0, 3), (0, 4)), [1, 2, 1])]
    assert (((0, 3), (0, 4), (2, 5)), [1, 1, 1]) in six[3]
    for t in (1, 2, 3, 17, 1000):
        def best(rows):
            return min(a + t * b + c for _, (a, b, c) in rows)
        assert best(six[2]) == 2 * t + 2
        assert best(six[3]) == t + 2
    print('Displayed-tree scores and component scores agree.')


if __name__ == '__main__':
    main()
