"""Small exact rooted scenarios for signed words of symbolic markers."""
from collections import deque
from itertools import product


def flip(block):
    return tuple(-item for item in reversed(block))


def edits(word, families, cap, segment_loss):
    n = len(word)
    if n < cap:
        missing = families.difference(map(abs, word))
        for gap in range(n + 1):
            for item in sorted(missing):
                for signed in (item, -item):
                    yield word[:gap] + (signed,) + word[gap:], "insert"
    for left in range(n):
        for right in range(left + 1, n + 1):
            block = word[left:right]
            remainder = word[:left] + word[right:]
            if segment_loss or len(block) == 1:
                yield remainder, "delete"
            if n + len(block) <= cap:
                yield word[:right] + block + word[right:], "duplicate"
            yield word[:left] + flip(block) + word[right:], "reverse"
            for gap in range(len(remainder) + 1):
                if gap != left:
                    yield remainder[:gap] + block + remainder[gap:], "transpose"


def scenario(observed, budget, segment_loss=False):
    """Return an optimal (count, tree, edge scripts) or None within budget."""
    if not observed or budget < 0 or any(0 in word for word in observed):
        raise ValueError("use one or more signed nonzero words and a nonnegative budget")
    words = [tuple(word) for word in observed]
    families = {abs(item) for word in words for item in word}
    cap = sum(map(len, words)) << budget
    if not segment_loss:
        cap = min(cap, max(map(len, words)) + budget)
    choices = [sign * item for item in sorted(families) for sign in (1, -1)]
    states = [word for length in range(cap + 1) for word in product(choices, repeat=length)]
    ids = {word: i for i, word in enumerate(states)}
    count = len(words)
    start_ids = [ids[word] for word in words]

    # Keep all clipped directed shortest paths once, including their predecessor.
    routes = []
    for start in states:
        route = {ids[start]: (0, None, None)}
        queue = deque([ids[start]])
        while queue:
            i = queue.popleft()
            depth = route[i][0]
            if depth == budget:
                continue
            for next_word, move in edits(states[i], families, cap, segment_loss):
                j = ids[next_word]
                if j not in route:
                    route[j] = (depth + 1, i, move)
                    queue.append(j)
        routes.append(route)

    # D is a partial subtree rooted at a word; G adds its incoming edge.
    infinity = budget + 1
    all_leaves = (1 << count) - 1
    D, G, split, child_root = {}, {}, {}, {}
    for subset in range(1, all_leaves + 1):
        best = [infinity] * len(states)
        cuts = [None] * len(states)
        if subset.bit_count() == 1:
            index = subset.bit_length() - 1
            best[start_ids[index]] = 0
        else:
            anchor = subset & -subset
            left = (subset - 1) & subset
            while left:
                if left & anchor:
                    right = subset ^ left
                    for i, (first, second) in enumerate(zip(G[left], G[right])):
                        total = first + second
                        if total < best[i]:
                            best[i], cuts[i] = total, (left, right)
                left = (left - 1) & subset
        D[subset], split[subset] = best, cuts
        if subset != all_leaves:
            inc = [infinity] * len(states)
            roots = [None] * len(states)
            for i, route in enumerate(routes):
                for j, (cost, _, _) in route.items():
                    total = cost + best[j]
                    if total < inc[i]:
                        inc[i], roots[i] = total, j
            G[subset], child_root[subset] = inc, roots

    def traceback(subset, i):
        cuts = split[subset][i]
        if cuts is None:
            return (subset.bit_length() - 1, states[i]), []
        children = []
        scripts = []
        for part in cuts:
            j = child_root[part][i]
            child, child_scripts = traceback(part, j)
            children.append(child)
            steps = []
            while j != i:
                _, previous, move = routes[i][j]
                steps.append((move, states[j]))
                j = previous
            scripts.append((subset, part, states[i], tuple(reversed(steps))))
            scripts.extend(child_scripts)
        return (states[i], *children), scripts

    root = min(range(len(states)), key=D[all_leaves].__getitem__)
    score = D[all_leaves][root]
    if score > budget:
        return None
    tree, scripts = traceback(all_leaves, root)
    return score, tree, scripts


def optimal_scenario(observed, segment_loss=False):
    """Compute an exact minimum by increasing the budget to a proved bound."""
    upper_bound = 3 * sum(map(len, observed))
    for budget in range(upper_bound + 1):
        result = scenario(observed, budget, segment_loss)
        if result is not None:
            return result
    raise AssertionError("the uniform feasible upper bound should be attained")
