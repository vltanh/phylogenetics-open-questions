"""Exact bounded edit scoring on synthetic signed permutations."""
from heapq import heappop, heappush


def flip(word):
    return tuple(-x for x in reversed(word))


def circle(word):
    marker = min(map(abs, word))
    if marker not in word:
        word = flip(word)
    offset = word.index(marker)
    return word[offset:] + word[:offset]


def adjacency(a, b):
    return min((a, b), (-b, -a))


def edges(word, circular):
    ends = word[1:] + (word[:1] if circular else ())
    return tuple(adjacency(a, b) for a, b in zip(word, ends))


def chunks(word, shared, circular):
    if circular:
        offset = next(i + 1 for i, edge in enumerate(edges(word, True)) if edge not in shared)
        word = word[offset:] + word[:offset]
    start = 0
    parts = []
    for i, edge in enumerate(edges(word, False), 1):
        if edge not in shared:
            parts.append(word[start:i])
            start = i
    return parts + [word[start:]]


def neighbors(word, circular, costs, available):
    # Reinsert at a different gap. For circular words the two ends of the
    # complementary arc are the old gap, so only its interior gaps are used.
    if circular:
        for start in range(len(word)):
            rotated = word[start:] + word[:start]
            for size in range(2, len(word) + 1):
                block, rest = rotated[:size], rotated[size:]
                if costs[0] <= available:
                    yield circle(flip(block) + rest), costs[0]
                for gap in range(1, len(rest)):
                    if costs[1] <= available:
                        yield circle(rest[:gap] + block + rest[gap:]), costs[1]
                    if costs[2] <= available:
                        yield circle(rest[:gap] + flip(block) + rest[gap:]), costs[2]
        return
    for start in range(len(word)):
        for end in range(start + 2, len(word) + 1):
            block = word[start:end]
            if costs[0] <= available:
                yield word[:start] + flip(block) + word[end:], costs[0]
            rest = word[:start] + word[end:]
            for gap in range(len(rest) + 1):
                if gap != start:
                    if costs[1] <= available:
                        yield rest[:gap] + block + rest[gap:], costs[1]
                    if costs[2] <= available:
                        yield rest[:gap] + flip(block) + rest[gap:], costs[2]


def direct_score(start, target, budget, costs, circular):
    if circular:
        start, target = circle(start), circle(target)
    queue = [(0, start)]
    best = {start: 0}
    target_edges = set(edges(target, circular))
    cheapest = min(costs)
    while queue:
        score, word = heappop(queue)
        if score != best[word]:
            continue
        if word == target:
            return score
        available = budget - score
        if available < cheapest:
            continue
        maximum_cuts = 2 if available < min(costs[1:]) else 3
        if len(target_edges.difference(edges(word, circular))) > maximum_cuts * (available // cheapest):
            continue
        for next_word, step in neighbors(word, circular, costs, available):
            total = score + step
            if next_word != target and total + cheapest > budget:
                continue
            if total <= budget and (next_word not in best or total < best[next_word]):
                best[next_word] = total
                heappush(queue, (total, next_word))
    return None


def length_profiles(lengths, cuts):
    # Larger allocations that would give the same length may be skipped.
    if not lengths:
        yield ()
        return
    length = lengths[0]
    for used in range(1 + min(cuts, (length - 1) // 2)):
        shorter = min(length, 2 * (used + 1))
        for suffix in length_profiles(lengths[1:], cuts - used):
            yield (shorter,) + suffix


def expand(word, blocks):
    result = []
    for item in word:
        block = blocks[abs(item) - 1]
        result.extend(block if item > 0 else flip(block))
    return tuple(result)


def reduced_endpoints(source, target, cuts, circular):
    shared = set(edges(source, circular)) & set(edges(target, circular))
    if circular and len(shared) == len(source):
        return
    source_parts = chunks(source, shared, circular)
    target_parts = chunks(target, shared, circular)
    parts = {abs(part[0]): i for i, part in enumerate(source_parts, 1)}
    parts.update({abs(part[-1]): i for i, part in enumerate(source_parts, 1)})
    order = []
    for part in target_parts:
        index = parts[abs(part[0])]
        original = source_parts[index - 1]
        assert part == original or part == flip(original)
        order.append(index if part == original else -index)
    for lengths in length_profiles(tuple(map(len, source_parts)), cuts):
        blocks = []
        next_marker = 1
        for length in lengths:
            blocks.append(tuple(range(next_marker, next_marker + length)))
            next_marker += length
        yield tuple(range(1, next_marker)), expand(order, blocks)


def bounded_score(source, target, budget, costs, circular=True):
    if not source or len(set(map(abs, source))) != len(source):
        raise ValueError("the source must use distinct nonzero markers")
    if 0 in source or len(source) != len(target) or set(map(abs, source)) != set(map(abs, target)):
        raise ValueError("the endpoints must use the same nonzero markers")
    if budget < 0 or len(costs) != 3 or min(costs) <= 0:
        raise ValueError("use a nonnegative budget and three positive costs")
    if circular:
        source, target = circle(source), circle(target)
    if source == target:
        return 0
    k = budget // min(costs)
    cuts = 3 * k
    if len(set(edges(source, circular)) - set(edges(target, circular))) > cuts:
        return None
    best = None
    for small_source, small_target in reduced_endpoints(source, target, cuts, circular):
        score = direct_score(small_source, small_target, budget, costs, circular)
        if score is not None and (best is None or score < best):
            best = score
            budget = score
    return best
