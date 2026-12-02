"""Exact TKF91 example, single-star optimizer and independent small oracles."""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod


@dataclass(frozen=True)
class Branch:
    """Rational specialization: mu=1, lambda=1/2, decay=exp(-t/2)."""

    decay: Q
    pi: tuple[Q, ...]
    rho = Q(1, 2)

    @property
    def survival(self):
        return self.decay ** 2

    @property
    def extinction(self):
        return (1 - self.decay) / (1 - self.rho * self.decay)

    @property
    def birth(self):
        return self.rho * self.extinction

    @property
    def birth_after_death(self):
        return 1 - self.extinction / (1 - self.survival)

    def letter(self, a, b):
        return self.decay * (a == b) + (1 - self.decay) * self.pi[b]

    def transition(self, previous, step):
        birth = self.birth_after_death if previous == "D" else self.birth
        if step == "I":
            return birth
        if step == "E":
            return (1 - birth) * (1 - self.rho)
        survival_weight = self.survival if step == "M" else 1 - self.survival
        return (1 - birth) * self.rho * survival_weight


def stationary(word, pi):
    return (1 - Branch.rho) * Branch.rho ** len(word) * prod(pi[x] for x in word)


def joint_pair(parent, child, states, branch):
    previous = "I"
    weight, i, j = Q(1), 0, 0
    for step in states:
        weight *= branch.transition(previous, step)
        if step == "M":
            weight *= branch.pi[parent[i]] * branch.letter(parent[i], child[j])
        elif step == "D":
            weight *= branch.pi[parent[i]]
        else:
            weight *= branch.pi[child[j]]
        i += step != "I"
        j += step != "D"
        previous = step
    assert (i, j) == (len(parent), len(child))
    return weight * branch.transition(previous, "E")


def reorient(states):
    flips = {"D": "I", "I": "D"}
    rev, gap = [], []
    for step in states:
        if step == "M":
            rev.extend(flips[g] for g in reversed(gap))
            rev.append(step)
            gap.clear()
        else:
            gap.append(step)
    rev.extend(flips[g] for g in reversed(gap))
    return tuple(rev)


@lru_cache(maxsize=None)
def pair_traces(len_parent, len_child):
    if (len_parent, len_child) == (0, 0):
        return ((),)
    paths = []
    for step, m, n in (("M", 1, 1), ("D", 1, 0), ("I", 0, 1)):
        if len_parent >= m and len_child >= n:
            paths.extend((step,) + tail for tail in pair_traces(len_parent - m, len_child - n))
    return tuple(paths)


def support(mask):
    return tuple(i for i in range(3) if mask & (1 << i))


STATES = tuple((mark, mask) for mark in ("M", "I") for mask in range(mark == "I", 8))
START = ("M", 7)
SILENT = ("M", 0)
ADVANCING = tuple(state for state in STATES if state != SILENT)


def star_transitions(branches):
    result = {}
    for parent_kind, parent_mask in STATES:
        parent = parent_kind, parent_mask
        active = range(3) if parent_kind == "M" else support(parent_mask)
        birth = {
            i: branch.birth if parent_mask & (1 << i) else branch.birth_after_death
            for i, branch in enumerate(branches) if i in active
        }
        stop = prod(1 - q for q in birth.values())
        result[parent, None] = stop * (1 - Branch.rho)
        for target in STATES:
            kind, mask = target
            if kind == "M":
                result[parent, target] = stop * Branch.rho * prod(
                    branch.survival if i in support(mask) else 1 - branch.survival
                    for i, branch in enumerate(branches)
                )
            else:
                used = support(mask)
                result[parent, target] = (prod(q if i in used else 1 - q for i, q in birth.items())
                                          if all(i in birth for i in used) else Q(0))
        assert sum(result[parent, target] for target in (None,) + STATES) == 1
    return result


def optimal_star(neighbors, branches):
    """Maximize the complete star likelihood. Return score, center and edge traces."""
    n = tuple(map(len, neighbors))
    transition = star_transitions(branches)
    pi = branches[0].pi
    common = tuple(range(len(pi)))
    letter_max = max(common, key=pi.__getitem__)
    word_max = {}
    direct = {}
    for pos in reversed(list(product(*(range(length + 1) for length in n)))):
        moves = []
        for target in ADVANCING:
            kind, mask = target
            used = support(mask)
            next_pos = tuple(p + (i in used) for i, p in enumerate(pos))
            if any(p > length for p, length in zip(next_pos, n)):
                continue
            if kind == "M":
                emission, letter = max(
                    (pi[z] * prod(branches[i].letter(z, neighbors[i][pos[i]]) for i in used), z)
                    for z in common
                )
            else:
                emission, letter = prod(pi[neighbors[i][pos[i]]] for i in used), None
            moves.append((target, next_pos, letter, emission * word_max[next_pos, target][0]))
        for state in STATES:
            options = [(transition[state, target] * suffix, target, end, letter)
                       for target, end, letter, suffix in moves]
            if pos == n:
                options.append((transition[state, None], None, pos, None))
            direct[pos, state] = max(options, key=lambda item: item[0])
        for state in STATES:
            score = direct[pos, state][0]
            with_silent = transition[state, SILENT] * pi[letter_max] * direct[pos, SILENT][0]
            word_max[pos, state] = ((with_silent, True) if with_silent > score else (score, False))
    score = word_max[(0, 0, 0), START][0]
    pos, state = (0, 0, 0), START
    center, traces = [], [[], [], []]
    while True:
        if word_max[pos, state][1]:
            center.append(letter_max)
            for trace in traces:
                trace.append("D")
            state = SILENT
        _, target, pos, letter = direct[pos, state]
        if target is None:
            break
        kind, mask = target
        if kind == "M":
            center.append(letter)
            for i, trace in enumerate(traces):
                trace.append("M" if i in support(mask) else "D")
        else:
            for i in support(mask):
                traces[i].append("I")
        state = target
    return score, tuple(center), tuple(tuple(trace) for trace in traces)


def conditional(parent, child, trace, branch):
    return joint_pair(parent, child, trace, branch) / stationary(parent, branch.pi)


def direct_star_score(center, neighbors, traces, branches):
    return stationary(center, branches[0].pi) * prod(
        conditional(center, y, trace, branch)
        for y, trace, branch in zip(neighbors, traces, branches)
    )


def local_oracle(neighbors, branches):
    pi = branches[0].pi
    alphabet = range(len(pi))
    maximum = Q(0)
    for n in range(2 * sum(map(len, neighbors)) + 2):
        for center in product(alphabet, repeat=n):
            edge_scores = [
                max(joint_pair(center, word, trace, branch)
                    for trace in pair_traces(n, len(word)))
                for branch, word in zip(branches, neighbors)
            ]
            maximum = max(maximum, prod(edge_scores) / stationary(center, pi) ** 2)
    return maximum


def verify_orientation(branches):
    count = 0
    words = [word for n in range(3) for word in product(range(2), repeat=n)]
    for parent, child, branch in product(words, words, branches):
        for trace in pair_traces(len(parent), len(child)):
            inverse = reorient(trace)
            assert reorient(inverse) == trace
            assert joint_pair(parent, child, trace, branch) == joint_pair(child, parent, inverse, branch)
            count += 1
    example = next(branch for branch in branches if branch.decay == Q(1, 2))
    scale = example.pi[0] * example.pi[1]
    assert joint_pair((0,), (1,), ("D", "I"), example) == scale / 108
    assert joint_pair((1,), (0,), ("I", "D"), example) == scale / 27
    return count


def optimize_tree(words, edges, root, interior):
    # The initial state places no letters at any internal vertex.
    words = {**words, **{v: () for v in interior}}
    trace = {edge: ("I",) * len(words[edge[1]]) for edge in edges}
    incident = {v: [edge for edge in edges if v in edge] for v in interior}

    def global_score():
        return stationary(words[root], next(iter(edges.values())).pi) * prod(
            conditional(words[a], words[b], trace[a, b], branch)
            for (a, b), branch in edges.items()
        )

    scores = [global_score()]
    assert scores[0] > 0
    while True:
        changed = False
        for center in interior:
            star = incident[center]
            neighbors = [words[a] if b == center else words[b] for a, b in star]
            branches = [edges[edge] for edge in star]
            old = [reorient(trace[e]) if e[1] == center else trace[e] for e in star]
            before = direct_star_score(words[center], neighbors, old, branches)
            best, new_center, proposed = optimal_star(neighbors, branches)
            assert before <= best
            if before == best:
                continue
            words[center] = new_center
            for e, a in zip(star, proposed):
                trace[e] = reorient(a) if e[1] == center else a
            next_score = global_score()
            assert next_score / scores[-1] == best / before > 1
            scores.append(next_score)
            changed = True
        if not changed:
            return words, trace, scores


def main():
    pi = Q(1, 3), Q(2, 3)
    branches = tuple(Branch(q, pi) for q in [Q(1, 2), Q(4, 5), Q(3, 4)])
    assert verify_orientation(branches) > 100
    cases = [((), (), ()), ((0,), (), ()), ((1,), (0,), (1,)), ((0, 1), (), (0,))]
    for neighbors in cases:
        best, center, traces = optimal_star(neighbors, branches)
        assert best == direct_star_score(center, neighbors, traces, branches)
        assert best == local_oracle(neighbors, branches)
        assert len(center) <= 2 * sum(map(len, neighbors)) + 1
    edges = {(0, 1): branches[1], (0, 2): branches[0], (0, 3): branches[2],
             (1, 4): branches[1], (1, 5): branches[2]}
    words = {0: (), 1: (), 2: (1,), 3: (1,), 4: (1,), 5: (1,)}
    for order in ((0, 1), (1, 0)):
        final_words, final_trace, scores = optimize_tree(words, edges, 0, order)
        assert len(scores) > 1
        assert [final_words[v] for v in range(2, 6)] == [words[v] for v in range(2, 6)]
        for node in order:
            incident = [edge for edge in edges if node in edge]
            adjacent = [final_words[a] if b == node else final_words[b] for a, b in incident]
            branch = [edges[e] for e in incident]
            outward = [reorient(final_trace[e]) if e[1] == node else final_trace[e] for e in incident]
            optimum, _, _ = optimal_star(adjacent, branch)
            assert direct_star_score(final_words[node], adjacent, outward, branch) == optimum
    print("Exact orientation, Eq. (4) star weights, brute block maxima and two whole-tree sweep orders passed.")


if __name__ == "__main__":
    main()
