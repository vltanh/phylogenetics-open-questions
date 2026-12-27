"""Binary selectors, chronological word scoring, pass decoding and local witnesses."""

from dataclasses import dataclass
from itertools import product
from random import Random

from reduction import Network
from verify import check_orchard, check_structure, scores, topological_order


@dataclass(frozen=True)
class Test:
    layer: int
    left: int
    right: int
    want: int


@dataclass(frozen=True)
class Rails:
    network: Network
    tests: dict
    private: list
    public: dict


def build_rails(count, events):
    """Use a separate pair of ports for each chronological event."""
    net = Network()
    tips = [net.node() for _ in range(count)]
    pending = tips.copy()
    net.ports = [[] for _ in tips]
    starts = [net.node(0) for _ in tips]
    for gate, leaf in zip(tips, starts):
        net.arc(gate, leaf)
    while len(pending) > 1:
        root = net.node()
        net.arc(root, pending.pop())
        net.arc(root, pending.pop())
        pending.append(root)
    tests = {}
    public = {}
    for row in events:
        assert row.left != row.right
        r = net.node()
        tests[r] = row
        for w in (row.left, row.right):
            v = net.node()
            net.arc(tips[w], v)
            net.ports[w].append(v)
            net.arc(v, r)
            tips[w] = v
        public[r] = net.node(row.want)
        net.arc(r, public[r])
    ends = [net.node(0) for _ in tips]
    for port, leaf in zip(tips, ends):
        net.arc(port, leaf)
    return Rails(net, tests, list(zip(starts, ends)), public)


def guarded(clauses, repetitions):
    """A tuple (u,v,d) is a monochromatic-sign clause, or an uncut test if d is None."""
    assert clauses and repetitions > 0
    owner = [v for u, w, _ in clauses for v in (u, w)]
    events = []
    for layer in range(repetitions + 2):
        if layer in (0, repetitions + 1):
            events.extend(Test(layer, 2*i, 2*i+1, 1) for i in range(len(owner)))
            continue
        for e, (_, _, demand) in enumerate(clauses):
            for d in ((0, 1) if demand is None else (demand,)):
                events.append(Test(layer, 4*e, 4*e+2, d))
        for i, u in enumerate(owner):
            for j, v in enumerate(owner):
                if u == v:
                    events.extend(Test(layer, 2*i, 2*j+1, d) for d in (0, 1))
    return build_rails(2*len(owner), events)


def violation(clauses, x):
    return sum(x[u] == x[v] if d is None else d not in (x[u], x[v])
               for u, v, d in clauses)


def chronological(rails):
    """Exact path DP. The first and last states pay their Hamming distance from zero."""
    states = range(1 << len(rails.private))
    dp = [x.bit_count() for x in states]
    for row in rails.tests.values():
        for w in (row.left, row.right):
            mask = 1 << w
            dp = [min(dp[x], 1 + dp[x ^ mask]) for x in states]
        dp = [dp[x] + (row.want not in ((x >> row.left) & 1, (x >> row.right) & 1))
              for x in states]
    return min(dp[x] + x.bit_count() for x in states)


def recover_topology(rails, order, selected):
    """Reconstruct parent choices from the nested leaf sets of the displayed tree."""
    net = rails.network
    below = {}
    for v in reversed(order):
        if v in net.states:
            below[v] = frozenset([v])
        else:
            below[v] = frozenset().union(
                *(below[w] for w in net.children[v] if selected.get(w, v) == v))
    clusters = set(below.values())
    gates = [min((c for c in clusters if a in c and b in c), key=len)
             for a, b in rails.private]
    out = {}
    for r, row in rails.tests.items():
        gate, = [i for i, c in enumerate(gates) if rails.public[r] in c]
        out[r] = net.parents[r][(row.left, row.right).index(gate)]
    assert out == selected


def examine(rails, clauses, repetitions, selected, x, score):
    """Check every incidence charge using an arbitrary legal switching and extension."""
    net = rails.network
    owner = [v for u, w, _ in clauses for v in (u, w)]
    assert all(x[v] == s for v, s in net.states.items())
    assert score == sum(x[u] != x[v] for u in x for v in net.children[u]
                        if selected.get(v, u) == u)
    used = 4 * len(clauses)
    outcomes = []
    for layer in range(1, repetitions+1):
        words = [[] for _ in rails.private]
        edge_bill = [0] * len(clauses)
        checks = [0] * len(owner)
        for r, row in rails.tests.items():
            if row.layer != layer:
                continue
            a, b = net.parents[r]
            words[row.left].append(x[a])
            words[row.right].append(x[b])
            toll = (x[selected[r]] != x[r]) + (x[r] != row.want)
            if row.right % 2:
                checks[row.left//2] += toll
            else:
                edge_bill[row.left//4] += toll
        flips = [sum(a != b for a, b in zip(z, z[1:])) for z in words]
        decoded = dict.fromkeys(owner, 0)
        for j, v in enumerate(owner):
            if flips[2*j+1] == 0:
                decoded[v] = 1 - words[2*j+1][0]
        for i, v in enumerate(owner):
            f = flips[2*i] + flips[2*i+1] + checks[i]
            if f == 0:
                assert set(words[2*i]) == {decoded[v]}
            edge_bill[i//2] += f
        for clause, fee in zip(clauses, edge_bill):
            assert violation([clause], decoded) <= fee
        outcomes.append(violation(clauses, decoded))
        used += sum(edge_bill)
    assert 4 * len(clauses) + repetitions * min(outcomes) <= used <= score


def half_solution(rails):
    """Check all Formulation 3 rows scaled by two."""
    net = rails.network
    rails_only = {v for track in net.ports for v in track}
    x = {v: (1, 1) if v in rails_only else (2, 0)
         for v in range(len(net.children))}
    for v, s in net.states.items():
        x[v] = (0, 2) if s else (2, 0)
    for r in rails.tests:
        x[r] = x[rails.public[r]]
    assert all(sum(p) == 2 and min(p) >= 0 for p in x.values())
    assert all(x[v][s] == 2 for v, s in net.states.items())
    cost = 0
    for v, parents in enumerate(net.parents):
        y = [1, 1] if len(parents) == 2 else [2] * len(parents)
        if len(parents) == 2:
            assert sum(y) == 2
        for u, weight in zip(parents, y):
            c = int((u in rails_only) != (v in rails_only) and len(parents) == 1)
            for a, b in zip(x[u], x[v]):
                assert c >= abs(a-b) + weight - 2
            cost += c
    assert cost == 2 * len(rails.private)


def run():
    rng = Random(277)
    examples = [
        [(0, 1, 0)], [(0, 0, None)],
        [(0, 0, 1), (0, 0, 0)],
        [(0, 1, 0), (0, 1, 1), (1, 2, 0)],
        [(0, 1, None), (1, 2, None), (2, 0, None)],
        [(0, 1, 0), (1, 1, 1), (0, 0, 1)],
    ]
    for clauses in examples:
        variables = sorted({v for a, b, _ in clauses for v in (a, b)})
        optimum = min(violation(clauses, dict(zip(variables, x)))
                      for x in product((0, 1), repeat=len(variables)))
        for t in (1, 3):
            rails = guarded(clauses, t)
            net = rails.network
            order = topological_order(net)
            check_structure(net, order, graph_case=True, stack_free=True)
            check_orchard(net)
            half_solution(rails)
            expected = 4 * len(clauses) + t * optimum
            assert chronological(rails) == expected
            retics = list(rails.tests)
            exhaust = len(retics) <= 14
            if exhaust:
                picks = product(*(net.parents[v] for v in retics))
            else:
                picks = ([rng.choice(net.parents[v]) for v in retics] for _ in range(14))
            best = len(order)
            for choice in picks:
                selected = dict(zip(retics, choice))
                recover_topology(rails, order, selected)
                score, x = scores(net, order, selected)
                best = min(best, score)
                examine(rails, clauses, t, selected, x, score)
            assert best == expected if exhaust else best >= expected
            for _ in range(30):
                selected = {v: rng.choice(net.parents[v]) for v in retics}
                x = {v: rng.randrange(2) for v in order} | net.states
                score = sum(x[selected.get(v, ps[0])] != x[v]
                            for v, ps in enumerate(net.parents) if ps)
                examine(rails, clauses, t, selected, x, score)

    for k in (2, 5, 17):
        rails = build_rails(2, [Test(i, 0, 1, d) for i in range(k) for d in (0, 1)])
        order = topological_order(rails.network)
        check_structure(rails.network, order, graph_case=True, stack_free=True)
        check_orchard(rails.network)
        current = {0}
        fixed = {}
        for r, row in reversed(list(rails.tests.items())):
            if row.want not in current:
                current.add(row.want)
            else:
                assert {row.want} < current
                current = {row.want}
            fixed[r] = rails.network.parents[r][0]
        assert current == {0}
        # Algorithm 2 of arXiv:2606.26919v3 uses unions on ties. Process ready
        # continuations and propagate the gate's forced zero through all ports.
        rows = []
        state = [{0}, {0}]
        for row in reversed(list(rails.tests.values())):
            assert len({row.want} & state[0]) == len({row.want} & state[1])
            state = [s | {row.want} for s in state]
            rows.append(state)
        gate = [s & {0} for s in state]
        assert gate == [{0}, {0}]
        for state in reversed(rows):
            assert all(x <= y for x, y in zip(gate, state))
        assert sum(test.want != 0 for test in rails.tests.values()) == k
        optimal = {r: rails.network.parents[r][row.want] for r, row in rails.tests.items()}
        assert scores(rails.network, order, fixed)[0] == k
        assert scores(rails.network, order, optimal)[0] == chronological(rails) == 2
    print("Selector charges, gate reconstruction, alternating choices and LP rows passed.")
