"""Exact CPPP under the two algorithms in the paper.

A column is (positive_mask, eligible_zero_mask) on row_count indexed taxa.
The returned pair for a column is (gain_mask, loss_mask).
"""
from collections import defaultdict, deque
from itertools import combinations, product


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def compatible(first, second):
    return not (first & second and first & ~second and second & ~first)


def validate(row_count, columns):
    universe = (1 << row_count) - 1
    for positive, eligible in columns:
        if (positive | eligible) & ~universe or positive & eligible:
            raise ValueError("column masks must be disjoint subsets of the taxa")
    return universe


def two_sat(classes):
    """Each member of classes supplies two pairs of gain/loss extents."""
    size = 2 * len(classes)
    arcs = [[] for _ in range(size)]
    reverse = [[] for _ in range(size)]

    def add_edge(source, target):
        arcs[source].append(target)
        reverse[target].append(source)

    for first, second in combinations(range(len(classes)), 2):
        for i, j in product((0, 1), repeat=2):
            if any(
                not compatible(a, b)
                for a in classes[first][i]
                for b in classes[second][j]
            ):
                a, b = 2 * first + i, 2 * second + j
                add_edge(a, b ^ 1)
                add_edge(b, a ^ 1)

    visited = set()
    order = []
    for literal in range(size):
        if literal in visited:
            continue
        stack = [(literal, iter(arcs[literal]))]
        visited.add(literal)
        while stack:
            vertex, neighbors = stack[-1]
            neighbor = next(neighbors, None)
            if neighbor is None:
                order.append(vertex)
                stack.pop()
            elif neighbor not in visited:
                visited.add(neighbor)
                stack.append((neighbor, iter(arcs[neighbor])))

    components = [-1] * size
    component = 0
    for literal in reversed(order):
        if components[literal] >= 0:
            continue
        stack = [literal]
        components[literal] = component
        while stack:
            vertex = stack.pop()
            for neighbor in reverse[vertex]:
                if components[neighbor] < 0:
                    components[neighbor] = component
                    stack.append(neighbor)
        component += 1

    if any(components[i] == components[i + 1] for i in range(0, size, 2)):
        return None
    return [
        choices[components[2 * i + 1] > components[2 * i]]
        for i, choices in enumerate(classes)
    ]


def solve_one_zero(row_count, columns):
    columns = tuple(columns)
    validate(row_count, columns)
    if any(eligible.bit_count() > 1 for _, eligible in columns):
        raise ValueError("the 2-SAT algorithm permits at most one eligible zero per column")
    return two_sat(
        [
            ((positive, 0), (positive | eligible, eligible))
            if positive else ((0, 0), (0, 0))
            for positive, eligible in columns
        ]
    )


def ancestor_sets(parents):
    """Return strict ancestors in a parent map with outside root len(parents)."""
    root = len(parents)
    result = []
    for event in range(root):
        ancestors = set()
        parent = parents[event]
        while parent != root:
            if parent == event or parent in ancestors:
                return None
            ancestors.add(parent)
            parent = parents[parent]
        result.append(ancestors)
    return result


def least_horn_model(rules):
    """A rule is (tuple of distinct premise variables, conclusion or None)."""
    pending = []
    watch = defaultdict(list)
    queue = deque()
    reached = set()
    for index, (premises, conclusion) in enumerate(rules):
        pending.append(len(premises))
        if premises:
            for variable in premises:
                watch[variable].append(index)
        else:
            queue.append(conclusion)
    while queue:
        variable = queue.popleft()
        if variable is None:
            return None
        if variable in reached:
            continue
        reached.add(variable)
        for index in watch[variable]:
            pending[index] -= 1
            if pending[index] == 0:
                queue.append(rules[index][1])
    return reached


def solve_event_forests(row_count, columns):
    columns = tuple(columns)
    universe = validate(row_count, columns)
    fixed = {positive for positive, eligible in columns if positive and not eligible}
    if any(not compatible(a, b) for a, b in combinations(sorted(fixed), 2)):
        return None

    flexible = {
        column: i for i, column in enumerate(
            c for c, (positive, eligible) in enumerate(columns) if positive and eligible
        )
    }
    count = 2 * len(flexible)
    base_rules = []

    for column, index in flexible.items():
        positive, eligible = columns[column]
        for row in range(row_count):
            gain, loss = (2 * index, row), (2 * index + 1, row)
            if 1 << row & positive:
                base_rules.extend([((), gain), ((loss,), None)])
            elif 1 << row & eligible:
                base_rules.extend([((gain,), loss), ((loss,), gain)])
            else:
                base_rules.extend([((gain,), None), ((loss,), None)])

    for e in range(count):
        for j, cluster in enumerate(sorted(fixed)):
            inside, outside = (e, j, True), (e, j, False)
            for row in members(cluster):
                base_rules.extend([(((e, row),), inside), ((inside, outside), (e, row))])
            for row in members(universe ^ cluster):
                base_rules.append((((e, row),), outside))

    for parents in product(range(count + 1), repeat=count):
        ancestors = ancestor_sets(parents)
        if ancestors is None:
            continue
        rules = base_rules.copy()
        for a, b in combinations(range(count), 2):
            for row in range(row_count):
                if a in ancestors[b]:
                    rules.append((((b, row),), (a, row)))
                elif b in ancestors[a]:
                    rules.append((((a, row),), (b, row)))
                else:
                    rules.append((((a, row), (b, row)), None))
        model = least_horn_model(rules)
        if model is None:
            continue
        masks = [
            sum(1 << row for row in range(row_count) if (e, row) in model)
            for e in range(count)
        ]
        return [
            (masks[2 * flexible[j]], masks[2 * flexible[j] + 1])
            if j in flexible else (positive, 0)
            for j, (positive, _) in enumerate(columns)
        ]
    return None


def event_tree(row_count, extents):
    """Return node records (parent, signed events, observed row labels)."""
    event_at = defaultdict(list)
    for c, (gain, loss) in enumerate(extents):
        if gain:
            event_at[gain].append((c, 1))
        if loss:
            event_at[loss].append((c, 0))
    clusters = sorted(event_at, key=lambda x: (-x.bit_count(), x))
    records = [(-1, [], [])]
    for i, cluster in enumerate(clusters):
        supersets = [j + 1 for j, parent in enumerate(clusters[:i]) if not (cluster & ~parent)]
        records.append((max(supersets, default=0), event_at[cluster], []))
    for row in range(row_count):
        low_node = max((i + 1 for i, c in enumerate(clusters) if c & (1 << row)), default=0)
        records[low_node][2].append(row)
    return records


def solve_sparse_exceptions(row_count, columns):
    columns = tuple(columns)
    validate(row_count, columns)
    choices = []
    for positive, eligible in columns:
        if not positive:
            choices.append([((0, 0), (0, 0))])
        elif eligible.bit_count() <= 1:
            choices.append([((positive, 0), (positive | eligible, eligible))])
        else:
            options = []
            loss = eligible
            while True:
                extents = (positive | loss, loss)
                options.append((extents, extents))
                if not loss:
                    break
                loss = (loss - 1) & eligible
            choices.append(options)
    for branch in product(*choices):
        result = two_sat(branch)
        if result is not None:
            return result
    return None


def solve(row_count, columns):
    columns = tuple(columns)
    validate(row_count, columns)
    unconflicted = [True] * len(columns)
    for i, j in combinations(range(len(columns)), 2):
        if not compatible(columns[i][0], columns[j][0]):
            unconflicted[i] = unconflicted[j] = False
    reduced = [column for i, column in enumerate(columns) if not unconflicted[i]]
    exceptions = sum(o.bit_count() for p, o in reduced if p and o.bit_count() > 1)
    if not exceptions:
        extents = solve_one_zero(row_count, reduced)
    else:
        k = sum(bool(p and o) for p, o in reduced)
        forest_cost = (2 * k + 1) ** (2 * k) * (k + 1) * (k + len(reduced) + 1)
        sparse_cost = (1 << exceptions) * (len(reduced) + 1) ** 2
        extents = (
            solve_sparse_exceptions(row_count, reduced)
            if sparse_cost <= forest_cost
            else solve_event_forests(row_count, reduced)
        )
    if extents is None:
        return None
    current = dict(zip((i for i, keep in enumerate(unconflicted) if not keep), extents))
    for i, remove in enumerate(unconflicted):
        if not remove:
            continue
        cluster = columns[i][0]
        if cluster:
            for j, (gain, loss) in current.items():
                if not (columns[j][0] & ~cluster):
                    current[j] = gain & cluster, loss & cluster
                else:
                    current[j] = (
                        gain if not (cluster & ~gain) else gain & ~cluster,
                        loss if not (cluster & ~loss) else loss & ~cluster,
                    )
        current[i] = cluster, 0
    return [current[i] for i in range(len(columns))]
