"""Exact genotype phasing with sparse heterozygosity."""

from collections import defaultdict
from itertools import combinations, product


def clean(rows):
    rows = tuple(dict.fromkeys(tuple(row) for row in rows))
    width = len(rows[0]) if rows else 0
    if any(len(row) != width or any(a not in (0, 1, 2) for a in row) for row in rows):
        raise ValueError("input must be a rectangular ternary genotype matrix")
    if any(sum(row[j] == 2 for row in rows) > 2 for j in range(width)):
        raise ValueError("each column may have at most two heterozygous entries")
    return rows, width


def gamete_mask(first, second):
    return sum(1 << (2 * p + q) for p in ((0, 1) if first == 2 else (first,))
               for q in ((0, 1) if second == 2 else (second,)))


def phase_constraints(rows, width):
    """Return unary parity conditions and equalities between two rows, or None."""
    unary = []
    equal = []
    for a, b in combinations(range(width), 2):
        partial = 0
        double = []
        for i, row in enumerate(rows):
            if row[a] == row[b] == 2:
                double.append(i)
            else:
                partial |= gamete_mask(row[a], row[b])
        if partial == 15:
            return None
        if not double:
            continue
        permitted = [p for p, mask in enumerate((0b1001, 0b0110)) if partial | mask != 15]
        if not permitted:
            return None
        if len(permitted) == 1:
            unary.extend((i, a, b, permitted[0]) for i in double)
        if len(double) == 2:
            equal.append((*double, a, b))
    return unary, equal


def degree_bound(rows, width):
    """Return p + sum(q-1) over two-row ambiguity components with q shared sites."""
    neighbors = [defaultdict(int) for _ in rows]
    private = 0
    for column in range(width):
        incident = [i for i, row in enumerate(rows) if row[column] == 2]
        if len(incident) == 1:
            private += 1
        elif len(incident) == 2:
            i, j = incident
            neighbors[i][j] += 1
            neighbors[j][i] += 1
    return private + sum(q - 1 for i, ns in enumerate(neighbors) for j, q in ns.items()
                         if i < j and len(ns) == len(neighbors[j]) == 1)


def gauge_bits(rows, width):
    """Choose a reference heterozygous site for each unordered row pair."""
    incident = [sum(row[j] == 2 for row in rows) for j in range(width)]
    bits = {}
    next_bit = 1
    for i, row in enumerate(rows):
        ambiguous = sorted((j for j, a in enumerate(row) if a == 2), key=lambda j: -incident[j])
        if ambiguous:
            bits[i, ambiguous[0]] = 0
        for j in ambiguous[1:]:
            bits[i, j] = next_bit
            next_bit <<= 1
    return bits


def equations(constraints, bits):
    unary, equal = constraints
    for i, a, b, sign in unary:
        yield bits[i, a] ^ bits[i, b], sign
    for i, j, a, b in equal:
        yield bits[i, a] ^ bits[i, b] ^ bits[j, a] ^ bits[j, b], 0


def echelon(rows):
    pivots = {}
    for row, sign in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row, sign
                break
            other, value = pivots[pivot]
            row ^= other
            sign ^= value
        else:
            if sign:
                return None
    return sorted(pivots.items())


def resolved_pair(row, i, bits, solution):
    first = tuple(a if a < 2 else bool(solution & bits[i, j]) for j, a in enumerate(row))
    second = tuple(a if a < 2 else 1 - first[j] for j, a in enumerate(row))
    return first, second


def solutions(free_bits, pivot_rows):
    pivots = {j for j, _ in pivot_rows}
    free = [j for j in bit_indices(free_bits) if j not in pivots]
    for decision in range(1 << len(free)):
        solution = sum((decision >> i & 1) << j for i, j in enumerate(free))
        for j, (row, sign) in pivot_rows:
            solution |= ((solution & row).bit_count() % 2 ^ sign) << j
        yield solution


def bit_indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def perfect_solutions(matrix):
    """Generate every phylogeny-compatible tuple of unordered genotype resolutions."""
    rows, width = clean(matrix)
    constraints = phase_constraints(rows, width)
    if constraints is None:
        return
    bits = gauge_bits(rows, width)
    pivot_rows = echelon(equations(constraints, bits))
    if pivot_rows is None:
        return
    bound = degree_bound(rows, width)
    all_bits = sum(bits.values())
    assert all_bits.bit_count() - len(pivot_rows) <= bound
    for solution in solutions(all_bits, pivot_rows):
        yield tuple(resolved_pair(row, i, bits, solution) for i, row in enumerate(rows))


def solve_affine(matrix):
    best = None
    for pairs in perfect_solutions(matrix):
        distinct = {haplotype for pair in pairs for haplotype in pair}
        if best is None or len(distinct) < len(best):
            best = distinct
    return best


def shared_components(rows, width):
    carriers = [tuple(i for i, row in enumerate(rows) if row[j] == 2) for j in range(width)]
    adjacent = [set() for _ in rows]
    for support in carriers:
        if len(support) == 2:
            i, j = support
            adjacent[i].add(j)
            adjacent[j].add(i)
    groups = []
    group_at = {}
    for start in range(len(rows)):
        if start in group_at:
            continue
        current = [start]
        group_at[start] = len(groups)
        for i in current:
            for j in sorted(adjacent[i]):
                if j not in group_at:
                    group_at[j] = len(groups)
                    current.append(j)
        groups.append(current)
    return carriers, groups, group_at


def normalized(haplotype, sites):
    return tuple(haplotype[j] ^ haplotype[sites[0]] for j in sites)


def doubleton_options(rows, bits, rows_here, sites, special, baselines,
                      private, variables, pivot_rows):
    """Keep all feasible matching patterns and one best choice outside them."""
    def haplotypes_for(solution):
        return {h for i in rows_here for h in resolved_pair(rows[i], i, bits, private | solution)}
    def pattern_for(solution):
        return tuple(bool(bits[rows_here[0], j] & solution) for j in sites)
    def assignment(pattern):
        return sum(bits[i, j] for i in rows_here for j, value in zip(sites, pattern) if value)
    def feasible(solution):
        return all((solution & row).bit_count() % 2 == sign for _, (row, sign) in pivot_rows)

    options = []
    generic_best = None
    fixed_patterns = {normalized(h, sites) for h in baselines}
    for pattern in sorted(special | fixed_patterns):
        choice = assignment(pattern)
        if feasible(choice):
            haplotypes = haplotypes_for(choice)
            if pattern in special:
                options.append(haplotypes)
            elif generic_best is None or len(haplotypes - baselines) < len(generic_best - baselines):
                generic_best = haplotypes

    # At most len(special | fixed_patterns) solutions are skipped, because the
    # normalized template determines the shared phase of both rows.
    for choice in solutions(variables, pivot_rows):
        pattern = pattern_for(choice)
        if pattern in special or pattern in fixed_patterns:
            continue
        haplotypes = haplotypes_for(choice)
        if generic_best is None or len(haplotypes - baselines) < len(generic_best - baselines):
            generic_best = haplotypes
        break
    if generic_best is not None:
        options.append(generic_best)
    return options


def solve_private(matrix):
    """Exact MPPH using at most 2^p max(1,p)^p combinations up to polynomial work."""
    rows, width = clean(matrix)
    constraints = phase_constraints(rows, width)
    if constraints is None:
        return None
    bits = gauge_bits(rows, width)
    carriers, groups, group_at = shared_components(rows, width)
    private_bits = sum(bit for (i, j), bit in bits.items() if len(carriers[j]) == 1)
    group_bits = [0] * len(groups)
    for (i, j), bit in bits.items():
        if len(carriers[j]) == 2:
            group_bits[group_at[i]] |= bit
    by_bit = {bit_index: group for group, mask in enumerate(group_bits)
              for bit_index in bit_indices(mask)}

    by_group = [[] for _ in groups]
    pure_private = []
    for vector, sign in equations(constraints, bits):
        residual = vector & ~private_bits
        data = (residual, vector & private_bits, sign)
        if residual:
            group = by_bit[residual.bit_length() - 1]
            assert not residual & ~group_bits[group]
            by_group[group].append(data)
        else:
            pure_private.append(data)

    doubletons = [i for i, group in enumerate(groups) if len(group) == 2]
    shared_sites = {
        i: tuple(j for j, support in enumerate(carriers)
                 if len(support) == 2 and group_at[support[0]] == i)
        for i in doubletons
    }
    special = {
        i: {normalized(rows[groups[j][0]], shared_sites[i]) for j in doubletons if i != j}
        for i in doubletons
    }
    assert len(doubletons) <= sum(len(support) == 1 for support in carriers)
    best = None
    for private in solutions(private_bits, []):
        if any((private & mask).bit_count() % 2 != sign for _, mask, sign in pure_private):
            continue
        pivot_lists = [echelon((left, (private & right).bit_count() % 2 ^ sign)
                              for left, right, sign in system) for system in by_group]
        if any(pivots is None for pivots in pivot_lists):
            continue
        baselines = set()
        for g, indices in enumerate(groups):
            if len(indices) != 2:
                assert group_bits[g].bit_count() == len(pivot_lists[g])
                shared = next(solutions(group_bits[g], pivot_lists[g]))
                baselines.update(h for i in indices
                                 for h in resolved_pair(rows[i], i, bits, private | shared))
        domains = [
            doubleton_options(rows, bits, groups[i], shared_sites[i], special[i],
                              baselines, private, group_bits[i], pivot_lists[i])
            for i in doubletons
        ]
        for choices in product(*domains):
            witnesses = baselines.union(*choices)
            if best is None or len(witnesses) < len(best):
                best = witnesses
    return best


def compatible(first, second):
    return all(a == b or a == 2 or b == 2 for a, b in zip(first, second))


def local_phases(row):
    het = [j for j, a in enumerate(row) if a == 2]
    if not het:
        return ((row, row),)
    result = []
    for tail in product((0, 1), repeat=len(het) - 1):
        first, second = list(row), list(row)
        for j, bit in zip(het, (0, *tail)):
            first[j], second[j] = bit, 1 - bit
        result.append((tuple(first), tuple(second)))
    return tuple(result)


def bag_adjacency(bags, edges, row_count):
    adjacency = [[] for _ in bags]
    for a, b in edges:
        if a == b or min(a, b) < 0 or max(a, b) >= len(bags):
            raise ValueError("invalid decomposition edge")
        adjacency[a].append(b)
        adjacency[b].append(a)
    seen = {0}
    order = [(0, None)]
    for v, p in order:
        for u in adjacency[v]:
            if u == p:
                continue
            if u in seen:
                raise ValueError("bag graph contains a cycle")
            seen.add(u)
            order.append((u, v))
    if len(seen) != len(bags):
        raise ValueError("bag graph is disconnected")
    for row in range(row_count):
        containing = {i for i, bag in enumerate(bags) if row in bag}
        if not containing or sum(1 for i, p in order if i in containing and p not in containing) != 1:
            raise ValueError("bags containing a row must induce a nonempty subtree")
    return order


def solve_decomposition(matrix, bags, edges, perfect=True):
    """Minimize distinct haplotypes on a supplied compatibility tree decomposition."""
    rows, width = clean(matrix)
    if not rows:
        return set()
    bags = [tuple(sorted(set(b))) for b in bags]
    if not bags or any(any(i < 0 or i >= len(rows) for i in bag) for bag in bags):
        raise ValueError("bags must be indexed by rows after deduplication")
    order = bag_adjacency(bags, edges, len(rows))
    bag_sets = [set(b) for b in bags]
    for i, j in combinations(range(len(rows)), 2):
        if compatible(rows[i], rows[j]) and not any({i, j} <= b for b in bag_sets):
            raise ValueError("a compatible row pair has no containing bag")

    constraints = phase_constraints(rows, width) if perfect else ([], [])
    if constraints is None:
        return None
    unary, equal = constraints
    domains = [local_phases(row) for row in rows]
    for i, a, b, value in unary:
        domains[i] = tuple(pair for pair in domains[i] if pair[0][a] ^ pair[0][b] == value)
    if any(not domain for domain in domains):
        return None

    local_tests = [[] for _ in bags]
    for i, j, a, b in equal:
        if not compatible(rows[i], rows[j]):
            return None
        containing = next(v for v, bag in enumerate(bag_sets) if {i, j} <= bag)
        local_tests[containing].append((i, j, a, b))

    carrier = defaultdict(set)
    for i, domain in enumerate(domains):
        for pair in domain:
            for haplotype in pair:
                carrier[haplotype].add(i)
    local_cost = [set() for _ in bags]
    for haplotype, scope in carrier.items():
        containing = next(v for v, bag in enumerate(bag_sets) if scope <= bag)
        local_cost[containing].add(haplotype)

    children = defaultdict(list)
    for v, p in order[1:]:
        children[p].append(v)
    result = {}
    for v, parent in reversed(order):
        own_boundary = tuple(sorted(bag_sets[v] & bag_sets[parent])) if parent is not None else ()
        child_boundary = {u: tuple(sorted(bag_sets[v] & bag_sets[u])) for u in children[v]}
        choices = {}
        for pairs in product(*(domains[i] for i in bags[v])):
            table = dict(zip(bags[v], pairs))
            if any(table[i][0][a] ^ table[i][0][b] != table[j][0][a] ^ table[j][0][b]
                   for i, j, a, b in local_tests[v]):
                continue
            cost = len({h for pair in pairs for h in pair} & local_cost[v])
            child_states = []
            for u in children[v]:
                received = result[u].get(tuple(table[i] for i in child_boundary[u]))
                if received is None:
                    break
                cost += received[0]
                child_states.append(received)
            else:
                key = tuple(table[i] for i in own_boundary)
                if key not in choices or cost < choices[key][0]:
                    choices[key] = cost, pairs, child_states
        result[v] = choices
    if () not in result[0]:
        return None
    optimum = set()
    remaining = [result[0][()]]
    while remaining:
        _, pairs, children = remaining.pop()
        optimum.update(h for pair in pairs for h in pair)
        remaining.extend(children)
    return optimum
