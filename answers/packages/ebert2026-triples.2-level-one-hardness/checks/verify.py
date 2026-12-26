"""Check the Boolean relation, witnesses, level-one anchor and tree padding."""

from itertools import combinations, product

from reduction import (Builder, Network, boolean_constraints, boolean_relation, build_instance,
                       construct_witness, decode_master_colors, triple, truth)


def check_witnesses():
    counts = [0, 0]
    for n in range(1, 6):
        possible = tuple(combinations(range(1, n + 1), 3))
        masks = range(1 << len(possible)) if n < 5 else (
            *range(0, 1 << len(possible), 37), (1 << len(possible)) - 1,
        )
        for mask in masks:
            clauses = tuple(c for j, c in enumerate(possible) if mask & (1 << j))
            relations = boolean_constraints(n, clauses)
            for assignment in product((False, True), repeat=n):
                actual = all(boolean_relation(*(truth(ref, assignment) for ref in c))
                             for c in relations)
                expected = all(len({assignment[i - 1] for i in c}) == 2 for c in clauses)
                assert actual == expected
                counts[0] += 1
                if not expected:
                    continue
                for style, degree in (("level-one", 2), ("reduced", 2), ("tree", 2),
                                      ("tree", 3), ("tree", 5), ("fixed-level", 2),
                                      ("fixed-level", 4)):
                    inst = build_instance(n, clauses, style, degree)
                    assert not inst.required & inst.forbidden
                    witness = construct_witness(inst, assignment)
                    assert {v for v in witness.parents if v not in witness.children} == set(inst.labels)
                    assert set(inst.labels) == {u for q in inst.required | inst.forbidden for u in q}
                    assert witness.agreeing(inst), (style, clauses, assignment)
                    assert decode_master_colors(inst, witness) == {
                        ref: truth(ref, assignment) for ref in inst.masters
                    }
                    for v in witness.parents:
                        parents = witness.parents[v]
                        if len(parents) == 2:
                            p, q = parents
                            assert p not in witness.ancestors(q) and q not in witness.ancestors(p)
                            assert len(witness.children[v]) == 1
                        else:
                            if v in witness.children:
                                maxdegree = degree if style == "tree" else 2
                                assert 2 <= len(witness.children[v]) <= maxdegree
                            assert len(parents) == (v != witness.root)
                    expected_hybrids = degree if style == "fixed-level" else int(style != "tree")
                    assert sum(len(p) == 2 for p in witness.parents.values()) == expected_hybrids
                    if style == "fixed-level":
                        assert witness.lca(2, 5) is None
                        assert not witness.displays(2, 5, 3 * degree)
                    for children in witness.children.values():
                        assert any(len(witness.parents[v]) == 1 for v in children)
                        for x, y in combinations(children, 2):
                            assert x not in witness.ancestors(y) and y not in witness.ancestors(x)
                    counts[1] += 1
    return counts


def projected_blob(arms, placements):
    """A one-reticulation blob with multileaf side exits and two exterior exits."""
    builder = Builder()
    left, right = arms
    bottom, outer_entry, outer_root = "bottom", "entry", "outside"
    groups = {pos: [] for pos in (
        *((0, i) for i in range(left)), *((1, i) for i in range(right)),
        bottom, outer_entry, outer_root,
    )}
    for label, pos in enumerate(placements):
        groups[pos].append(label)

    def nonempty(members, dummy):
        if not members:
            return dummy
        return members[0] if len(members) == 1 else builder.parent(*members)

    retic = builder.parent(nonempty(groups[bottom], 5))
    arm_tops = []
    for arm, length in enumerate(arms):
        current = retic
        for i in reversed(range(length)):
            side = groups[arm, i] or [6 + 3 * arm + i]
            current = builder.parent(current, *side)
        arm_tops.append(current)
    entry = builder.parent(*arm_tops, *groups[outer_entry])
    root = builder.parent(entry, *groups[outer_root]) if groups[outer_root] else entry
    return Network(root, builder.children), entry


def check_anchor():
    a, b, d, s, x = range(5)
    required = (triple(s, a, b), triple(a, d, s))
    forbidden = (triple(a, d, b), triple(a, d, x), triple(d, x, a))
    tested, passed = 0, 0
    for left, right in product((1, 2), repeat=2):
        positions = (
            *((0, i) for i in range(left)), *((1, i) for i in range(right)),
            "bottom", "entry", "outside",
        )
        for pos in product(positions, repeat=5):
            net, entry = projected_blob((left, right), pos)
            tested += 1
            if all(net.displays(*t) for t in required) and not any(
                net.displays(*t) for t in forbidden
            ):
                assert pos[d] == "bottom" and pos[a][0] in (0, 1) and pos[b][0] in (0, 1)
                assert pos[a][0] != pos[b][0] and pos[x][0] in (0, 1)
                assert net.lca(a, b) == entry
                passed += 1
    assert passed > 0
    return tested, passed


def main():
    fano = [(1, 2, 3), (1, 4, 5), (1, 6, 7), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 5, 6)]
    rows = boolean_constraints(7, fano)
    assert all(not all(boolean_relation(*(truth(ref, assignment) for ref in row)) for row in rows)
               for assignment in product((False, True), repeat=7))
    tested, witnesses = check_witnesses()
    arrangements, anchored = check_anchor()
    print(f"{tested} Boolean comparisons, {witnesses} agreeing witnesses, "
          f"{arrangements} blob arrangements of which {anchored} pass the anchor conditions")


if __name__ == "__main__":
    main()
