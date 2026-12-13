"""Cross-check the DP against recursive native joins on synthetic occurrences."""

from functools import cache
from itertools import product
from random import Random

from solve import Bundle, compatible_components, deletion_only_candidates, evaluate
from solve import minimum_join_plans, opposite


def path_of(ports, circular=False, copies=2):
    positions = [(port, tuple(f"row-{row}/instance-{i}" for row in range(copies)))
                 for i, port in enumerate(ports)]
    successors = positions[1:] + (positions[:1] if circular else [])
    return [
        Bundle(left, opposite(right), tuple(zip(x, y)))
        for (left, x), (right, y) in zip(positions, successors)
    ]


def direct_minimum(bundles, circular):
    @cache
    def visit(state):
        costs = [len(state)]
        for i in range(len(state) if circular and len(state) > 1 else len(state) - 1):
            j = (i + 1) % len(state)
            a, b = state[i], state[j]
            if (a.right[0] != b.left[0] or a.right[1] == b.left[1]
                    or len({a.left, a.right, b.left, b.right}) != 4):
                continue
            next_port = dict(b.rows)
            if {last for _, last in a.rows} != set(next_port):
                continue
            joined = Bundle(a.left, b.right,
                            tuple((first, next_port[last]) for first, last in a.rows))
            if j == 0:
                updated = (joined, *state[1:i])
            else:
                updated = (*state[:i], joined, *state[j + 1:])
            costs.append(visit(updated))
        return min(costs)
    return visit(tuple(bundles))


def run():
    abc = tuple((label, False) for label in "ABC")
    a, b, c = abc
    witness = path_of((a, b, a, c))
    assert len(minimum_join_plans(witness)) == 1
    stuck = [Bundle(a, opposite(a), tuple((p, r) for (p, _), (_, r)
                                           in zip(witness[0].rows, witness[1].rows))), witness[2]]
    assert direct_minimum(stuck, False) == 2

    # Two copies at the same named end cannot be confused with a single copy.
    a_to_b, b_to_c = path_of((a, b, c))
    one_copy = Bundle(b_to_c.left, b_to_c.right, b_to_c.rows[:1])
    assert len(minimum_join_plans([a_to_b, one_copy])) == 2
    try:
        list(compatible_components([a_to_b, a_to_b]))
    except ValueError:
        pass
    else:
        raise AssertionError("an occurrence side cannot have two adjacency intervals")

    count = 0
    signed = (*abc, *(opposite(port) for port in abc))
    for size in range(2, 6):
        for suffix in product(signed, repeat=size - 1):
            for circular in (False, True):
                bundles = path_of((a, *suffix), circular)
                plan = minimum_join_plans(bundles)
                assert len(plan) == direct_minimum(bundles, circular)
                for tree in plan:
                    assert evaluate(bundles, tree).rows
                count += 1

    rng = Random(318)
    for _ in range(240):
        order_one = tuple(rng.choice(signed) for _ in range(8))
        order_two = tuple(rng.choice(signed) for _ in range(6))
        a_path = path_of(order_one)
        b_cycle = [
            Bundle(edge.left, edge.right, tuple(("b/" + x, "b/" + y) for x, y in edge.rows))
            for edge in path_of(order_two, True)
        ]
        broken = a_path[:3] + a_path[4:]
        expected = (direct_minimum(a_path[:3], False) + direct_minimum(a_path[4:], False)
                    + direct_minimum(b_cycle, True))
        all_edges = broken + b_cycle
        rng.shuffle(all_edges)
        mixed = [edge.view(rng.choice((True, False))) for edge in all_edges]
        assert sorted(len(walk) for walk, _ in compatible_components(mixed)) == [3, 3, 6]
        plan = minimum_join_plans(mixed)
        assert len(plan) == expected
        for tree in plan:
            assert evaluate(mixed, tree).rows

    words = [tuple(s) for s in ("ABCD", "DACB", "AB", "A", "BC", "")]
    expected = (("ABCD",), ("DACB",), ("ABCD", "DACB"), ("ABCD", "DACB"),
                ("ABCD",), ("ABCD", "DACB"))
    expected = tuple(tuple(tuple(template) for template in candidates) for candidates in expected)
    assert deletion_only_candidates(words) == expected
    print(f"{count} exhaustive path and cycle instances, 240 shuffled multi-component")
    print("instances, one native greedy obstruction, and deletion-only cases passed")


if __name__ == "__main__":
    run()
