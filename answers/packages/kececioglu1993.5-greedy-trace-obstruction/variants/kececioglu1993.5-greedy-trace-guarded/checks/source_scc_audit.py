#!/usr/bin/env python3
"""Independent integration audit of literal alignment paths and source SCCs.

All optimal and greedy tie outcomes are computed, rather than following a
prescribed schedule. Precedence in the extended-component graph is IMMEDIATE,
as in the original paper. This checks the specified least-immediate-loss rule;
it does not reconstruct the paper's min-cut implementation.
"""
from functools import lru_cache


def audit(n, guarded):
    lengths = (n + 1, n + 1, 2)
    edges = [((0, i), (1, i + 1), 2 if guarded else 1) for i in range(n)]
    edges += [((0, n), (2, 0), 4 if guarded else 2),
              ((1, 0), (2, 1), 4 if guarded else 2)]
    if guarded:
        edges += [((0, i), (1, 0), 1) for i in range(n)]
        edges += [((1, 0), (2, 0), 1)]

    def transitions(state, restricted=False):
        front = {(row, state[row]) for row in range(3)
                 if state[row] < lengths[row]}
        remaining = [(a, b, w) for a, b, w in edges
                     if a[1] >= state[a[0]] and b[1] >= state[b[0]]]
        choices = [{(row, state[row]) for row in range(3) if mask >> row & 1}
                   for mask in range(1, 8)]
        choices = [column for column in choices if column <= front]
        if restricted:
            components = [{vertex} for vertex in sorted(front)]
            while True:
                merged = False
                for a, b, _ in remaining:
                    if a in front and b in front:
                        ai = next(i for i, c in enumerate(components) if a in c)
                        bi = next(i for i, c in enumerate(components) if b in c)
                        if ai != bi:
                            lo, hi = sorted((ai, bi))
                            components[lo] |= components[hi]
                            components.pop(hi)
                            merged = True
                            break
                if not merged:
                    break
            extended = []
            for component in components:
                expansion = set(component)
                for a, b, _ in remaining:
                    if a in component:
                        expansion.add(b)
                    if b in component:
                        expansion.add(a)
                extended.append(expansion)
            reach = [[any(a[0] == b[0] and a[1] + 1 == b[1]
                          for a in left for b in right)
                      for right in extended] for left in extended]
            for i in range(len(reach)):
                reach[i][i] = True
            for k in range(len(reach)):
                for i in range(len(reach)):
                    for j in range(len(reach)):
                        reach[i][j] |= reach[i][k] and reach[k][j]
            sources = [i for i in range(len(reach))
                       if all(not reach[j][i] or reach[i][j]
                              for j in range(len(reach)))]
            choices = [column for column in choices
                       if any(column <= components[i] for i in sources)]
        output = []
        for column in choices:
            target = tuple(state[row] + int((row, state[row]) in column)
                           for row in range(3))
            reward = sum(w for a, b, w in remaining if a in column and b in column)
            loss = sum(w for a, b, w in remaining if (a in column) != (b in column))
            output.append((target, reward, loss))
        return output

    @lru_cache(None)
    def optimal(state):
        return max((reward + optimal(target)
                    for target, reward, _ in transitions(state)), default=0)

    def greedy(restricted):
        @lru_cache(None)
        def outcomes(state):
            options = transitions(state, restricted)
            if not options:
                return 0, 0
            loss = min(value for _, _, value in options)
            ranges = [(reward + outcomes(target)[0], reward + outcomes(target)[1])
                      for target, reward, value in options if value == loss]
            return min(lo for lo, _ in ranges), max(hi for _, hi in ranges)
        return outcomes((0, 0, 0))

    return optimal((0, 0, 0)), greedy(False), greedy(True)


def main():
    for n in range(1, 13):
        pairwise = audit(n, False)
        guarded = audit(n, True)
        assert pairwise[0] == max(n + 2, 4), (n, pairwise)
        assert pairwise[1] == (4, 4), (n, pairwise)
        assert pairwise[2] == (max(n + 2, 4),) * 2, (n, pairwise)
        assert guarded == (max(2 * n + 4, 8), (8, 8), (8, 8)), (n, guarded)
    print('24 instances: exact optimum and every global/source-SCC greedy tie outcome passed.')
    print('The pairwise construction is NOT a counterexample to the source-restricted rule.')


if __name__ == '__main__':
    main()
