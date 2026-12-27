"""Exact search parameterized by the transfer budget and informative width.

The result contains the score, the ordered endpoints on each occupied
original edge, and a switch mask per event. Endpoints 2*j and 2*j+1
are respectively donor and recipient of event j. Bit i of a switch mask
selects transfer j at position i, including any constant sites in its block.
"""

from collections import defaultdict
from itertools import permutations, product
from math import inf

from one_transfer import indexed_tree, validate


def clock_orders(k, clocks):
    """Enumerate weak event orders after naming events by their first clock."""
    if clocks not in ("vertical", "both", "coparent", "stacked"):
        raise ValueError("Choose vertical, both, stacked or coparent clocks.")
    strict = tuple(range(k)) if clocks != "coparent" else ()
    if clocks == "vertical":
        yield strict, ()
        return
    for weak in product(range(k), repeat=k):
        if set(weak) != set(range(max(weak, default=-1)+1)):
            continue
        if not strict and weak != tuple(sorted(weak)):
            continue
        yield strict, weak


def band_lt(a, b):
    return a < b or a == b and a % 2 == 0


def timing_table(k, strict, weak, stacked=False):
    """Map each pair of original vertex times to permissible endpoint lists."""
    bands = list(product(range(2*len(strict)+1), range(2*max(weak, default=-1)+3)))
    transitions = defaultdict(list)
    for length in range(2*k+1):
        for seq in permutations(range(2*k), length):
            if any(x // 2 == y // 2 or (weak and not stacked and x % 2 == y % 2 == 1)
                   for x, y in zip(seq, seq[1:])):
                continue
            used = sum(1 << p for p in seq)
            times = [(2*strict[j//2]+1 if strict else 0,
                      2*weak[j//2]+1 if weak else 0) for j in seq]

            def legal(prev, nxt, receiver):
                return ((not strict or band_lt(prev[0], nxt[0]))
                        and (not weak or (prev[1] == nxt[1] if receiver
                                          else band_lt(prev[1], nxt[1]))))

            if any(not legal(times[j-1], times[j], seq[j] % 2)
                   for j in range(1, length)):
                continue
            for p in bands:
                if times and not legal(p, times[0], seq[0] % 2):
                    continue
                for q in bands:
                    if legal(times[-1] if times else p, q, False):
                        transitions[q].append((p, used, seq))
    return bands, transitions


def retain(table, key, price, trace):
    if price < table.get(key, (inf,))[0]:
        table[key] = price, trace


def transitions_score(labels, active, words, transitions):
    """Pay vertical changes, copying the donor at each selected recipient."""
    cost = {}
    sequences = {seq for options in transitions.values() for _, _, seq in options}
    for seq in sequences:
        for start in words:
            s, bill = start, 0
            for x in seq:
                j = x//2
                if x % 2:
                    s ^= (s ^ labels[j]) & active[j]
                else:
                    bill += (s ^ labels[j]).bit_count()
                    s = labels[j]
            for end in words:
                cost[seq, start, end] = bill + (s ^ end).bit_count()
    return cost


def solve_tree(arcs, root, bounds, tips, k, words, bands, transitions, labels, active):
    prices = transitions_score(labels, active, words, transitions)
    children = defaultdict(list)
    for parent, child in arcs:
        children[parent].append(child)
    below = {}

    def extend(parent, child):
        options = {}
        for (used, time, last), (bill, trace) in below.pop(child).items():
            for prev, added, seq in transitions[time]:
                if used & added:
                    continue
                route = trace + (((parent, child), seq),) if seq else trace
                for start in words:
                    retain(options, (used | added, prev, start),
                           bill + prices[seq, start, last], route)
        by_state = defaultdict(list)
        for (used, time, word), (bill, trace) in options.items():
            by_state[time, word].append((used, bill, trace))
        return by_state

    for u in reversed(bounds):
        if isinstance(u, int):
            below[u] = {(0, time, tips[u]): (0, ()) for time in bands}
            continue
        left, right = [extend(u, v) for v in children[u]]
        joint = {}
        for time, word in left.keys() & right.keys():
            for x, a, p in left[time, word]:
                for y, b, q in right[time, word]:
                    if x & y == 0:
                        retain(joint, (x | y, time, word), a+b, p+q)
        below[u] = joint
    full = (1 << (2*k)) - 1
    return min((value for (mask, _, _), value in below[root].items() if mask == full),
               key=lambda pair: pair[0], default=(inf, ()))


def exact(tree, columns, blocks, budget, clocks="both"):
    """Find a minimum for reduced networks or for optional passive spacers.

    Use coparent for the reduced co-parent model, both for the reduced
    intersection without adjacent recipients, stacked for the intersection
    allowing adjacency and vertical for strict vertical time. The latter gives
    the passive-spacer optimum by inserting one unlabelled subdivision
    point immediately above each recipient.
    """
    if not isinstance(budget, int) or budget < 0:
        raise ValueError("The budget must be a nonnegative integer.")
    arcs, root, bounds = indexed_tree(tree)
    n = (len(arcs)+2)//2
    validate(columns, blocks, n)
    live = [i for i, c in enumerate(columns) if len(set(c)) > 1]
    tips = [sum(columns[i][x] << j for j, i in enumerate(live)) for x in range(n)]
    words = range(1 << len(live))
    bit = {i: 1 << j for j, i in enumerate(live)}
    parts = [(sum(bit.get(i, 0) for i in block), block) for block in blocks]
    parts = [pair for pair in parts if pair[0]]
    switches = [sum(part[0] for part, take in zip(parts, flags) if take)
                for flags in product((False, True), repeat=len(parts))]

    def restore(answer):
        value, route, masks = answer
        full = tuple(sum(1 << i for live_mask, block in parts if live_mask & mask
                         for i in block) for mask in masks)
        return value, route, full

    optimum = (inf, (), ())
    for k in range(budget+1):
        for strict, weak in clock_orders(k, clocks):
            bands, transitions = timing_table(k, strict, weak, stacked=(clocks == "stacked"))
            for labels in product(words, repeat=k):
                for active in product(switches, repeat=k):
                    value, route = solve_tree(arcs, root, bounds, tips, k, words,
                                              bands, transitions, labels, active)
                    if value < optimum[0]:
                        optimum = value, route, active
                        if value == len(live):
                            return restore(optimum)
    return restore(optimum)
