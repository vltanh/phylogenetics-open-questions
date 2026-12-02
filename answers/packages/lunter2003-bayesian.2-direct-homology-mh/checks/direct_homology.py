"""Reference direct homology proposals and exact finite display refresh."""

from fractions import Fraction
from functools import cache


def canonical(blocks):
    return tuple(sorted(tuple(sorted(block)) for block in blocks))


def block_graph(state):
    owners = {residue: i for i, block in enumerate(state) for residue in block}
    successors = [set() for _ in state]
    for (leaf, position), block in owners.items():
        next_block = owners.get((leaf, position + 1))
        if next_block is not None:
            successors[block].add(next_block)
    return owners, successors


def reaches(successors, start, goal):
    seen = {start}
    pending = [start]
    while pending:
        vertex = pending.pop()
        for other in successors[vertex]:
            if other == goal:
                return True
            if other not in seen:
                seen.add(other)
                pending.append(other)
    return False


def replace_blocks(state, removed, added):
    return canonical([block for block in state if block not in removed] + list(added))


def guided_factor(a, b, cuts, epsilon):
    uniform = epsilon / (2 ** (len(a) + len(b) - 2))
    if epsilon == 1:
        return uniform
    if not cuts:
        raise ValueError("The tree guide needs at least one edge")
    left = {leaf for leaf, _ in a}
    right = {leaf for leaf, _ in b}
    all_leaves = left | right
    count = sum((cut & all_leaves) in (left, right) for cut in cuts)
    return uniform + (1 - epsilon) * Fraction(count, len(cuts))


def propose(state, cuts, epsilon, rng):
    """Propose a feasible partition and return its Hastings proposal factor."""
    owners, graph = block_graph(state)
    if len(owners) < 2:
        return state, Fraction(1)
    first, second = sorted(rng.sample(sorted(owners), 2))
    left_index, right_index = owners[first], owners[second]
    a = state[left_index]
    if left_index != right_index:
        b = state[right_index]
        if reaches(graph, left_index, right_index) or reaches(
            graph, right_index, left_index
        ):
            return state, Fraction(1)
        return replace_blocks(state, (a, b), (a + b,)), guided_factor(
            a, b, cuts, epsilon
        )

    if rng.randrange(epsilon.denominator) < epsilon.numerator:
        left = [first]
        right = [second]
        for residue in a:
            if residue not in (first, second):
                (left if rng.randrange(2) == 0 else right).append(residue)
    else:
        cut = rng.choice(cuts)
        if (first[0] in cut) == (second[0] in cut):
            return state, Fraction(1)
        left = [residue for residue in a if residue[0] in cut]
        right = [residue for residue in a if residue[0] not in cut]

    target = replace_blocks(state, (a,), (left, right))
    return target, 1 / guided_factor(left, right, cuts, epsilon)


def metropolis_step(state, current_weight, weight, cuts, epsilon, rng):
    """Use an externally supplied positive marginal posterior weight."""
    proposal, hastings = propose(state, cuts, epsilon, rng)
    if proposal == state:
        return state, current_weight
    candidate_weight = weight(proposal)
    accept = min(Fraction(1), candidate_weight * hastings / current_weight)
    if rng.randrange(accept.denominator) < accept.numerator:
        return proposal, candidate_weight
    return state, current_weight


def displays(state):
    """Return the total display count and its exact backward unranking function."""
    _, graph = block_graph(state)
    full = frozenset(range(len(state)))

    def predecessors(ideal):
        return (v for v in sorted(ideal) if not (graph[v] & ideal))

    @cache
    def count(ideal):
        if not ideal:
            return 1
        return sum(count(ideal - {v}) for v in predecessors(ideal))

    total_count = count(full)

    def unrank(rank):
        if not 0 <= rank < total_count:
            raise ValueError("Rank outside the display count")
        ideal = full
        backward = []
        while ideal:
            for v in predecessors(ideal):
                previous = ideal - {v}
                completions = count(previous)
                if rank < completions:
                    backward.append(state[v])
                    ideal = previous
                    break
                rank -= completions
            else:
                raise ValueError("Rank outside the display count")
        return tuple(reversed(backward))

    return total_count, unrank


def projected_step(state, display_transition, rng):
    """Run one display transition after an exact fresh lift, and forget its order."""
    count, unrank = displays(state)
    return canonical(display_transition(unrank(rng.randrange(count))))


def averaged_kernel(matrix, fibers, stationary):
    """Exact small-matrix projection for a partition of display indices."""
    marginals = tuple(sum(stationary[x] for x in fiber) for fiber in fibers)
    return tuple(
        tuple(
            sum(stationary[x] * matrix[x][y] for x in source for y in target)
            / marginals[i]
            for target in fibers
        )
        for i, source in enumerate(fibers)
    )
