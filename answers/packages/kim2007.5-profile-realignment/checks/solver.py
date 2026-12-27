"""Exact fixed-profile merge with Indelign-style branch widgets."""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod

READY = ("X", 0, False)
AFTER_INSERT = ("Y", 0, False)
AFTER_DELETE = ("D-end", 0, False)
STAY, INSERT, DELETE, MATCH = range(4)


@dataclass(frozen=True)
class LengthLaw:
    table: tuple = ()
    decay: F | None = None

    def weight(self, k):
        if self.decay is not None:
            return (1 - self.decay) * self.decay ** (k - 1)
        return self.table[k - 1] if 0 < k <= len(self.table) else F(0)

    def start(self):
        return 1 if self.decay is None else 1 - self.decay

    def extend(self, length):
        if self.decay is not None:
            return 1, self.decay
        after = length + 1
        return after, F(after <= len(self.table))

    def close(self, length):
        return self.weight(length) if self.decay is None else F(1)


@dataclass(frozen=True)
class Edge:
    parent: int
    child: int
    # F81 transition from x to y is a * 1[x=y] + (1-a) * pi[y].
    retention: F
    insert: F
    delete: F
    insertion_length: LengthLaw
    deletion_length: LengthLaw


@dataclass(frozen=True)
class Profile:
    leaves: tuple
    columns: tuple


@dataclass(frozen=True)
class Rules:
    # In common mode an event interval may not contain a branch-double-gap.
    # In trimmed mode those columns have zero physical length.
    common_lengths: bool = True
    split_deletions: bool = False


def closed(edge, phase, rules):
    kind, length, fresh = phase
    if kind == "I" and fresh:
        return AFTER_INSERT, edge.insertion_length.close(length)
    if kind == "D" and fresh:
        end = READY if rules.split_deletions else AFTER_DELETE
        return end, edge.deletion_length.close(length)
    return None, F(0)


def start_event(law, probability, kind):
    if law.decay is None and not law.table:
        return ()
    factor = probability * law.start()
    return (((kind, 1, True), factor),) if factor else ()


def at_widget(edge, phase, action, rules):
    if action == STAY:
        return ((phase, F(1)),)
    if action == INSERT:
        if phase != AFTER_INSERT:
            return start_event(edge.insertion_length, edge.insert, "I")
        return ()
    no_insert = F(1) if phase == AFTER_INSERT else 1 - edge.insert
    if action == DELETE:
        if phase == AFTER_DELETE and not rules.split_deletions:
            return ()
        return start_event(edge.deletion_length, no_insert * edge.delete, "D")
    return ((READY, no_insert * (1 - edge.delete)),)


@cache
def branch_next(edge, phase, action, cut, rules):
    if phase[0] not in ("I", "D"):
        return at_widget(edge, phase, action, rules)
    kind, length, _ = phase
    out = []
    expected = INSERT if kind == "I" else DELETE
    if action == expected:
        law = edge.insertion_length if kind == "I" else edge.deletion_length
        after, multiplier = law.extend(length)
        if multiplier:
            out.append(((kind, after, True), multiplier))
    if action == STAY and not rules.common_lengths:
        out.append(((kind, length, False), F(1)))
    if cut:
        new_phase, weight = closed(edge, phase, rules)
        if weight:
            out.extend((next_phase, weight * factor)
                       for next_phase, factor in at_widget(edge, new_phase, action, rules))
    return tuple(out)


@cache
def terminal(edge, phase, rules):
    factor = F(1)
    if phase[0] in ("I", "D"):
        phase, factor = closed(edge, phase, rules)
    return factor * (1 if phase == AFTER_INSERT else 1 - edge.insert)


def occupied(mask, node):
    return bool(mask & (1 << node))


def occupied_options(vertices, leaves, edges):
    """Connected ancestral occupancies indexed by their prescribed leaf mask."""
    leaf_bits = sum(1 << node for node in leaves)
    out = {}
    for mask in range(1, 1 << vertices):
        extant = mask & leaf_bits
        if extant == 0:
            continue
        links = sum(occupied(mask, e.parent) and occupied(mask, e.child) for e in edges)
        if links == mask.bit_count() - 1:
            out.setdefault(extant, []).append(mask)
    return out, leaf_bits


def column_probability(column, root, edges, pi):
    """Stationary substitution likelihood with a gap treated as unobserved."""
    children = {}
    for edge in edges:
        children.setdefault(edge.parent, []).append(edge)

    @cache
    def conditional(node, symbol):
        value = F(column[node] is None or column[node] == symbol)
        for edge in children.get(node, ()):
            value *= sum(
                (edge.retention * (symbol == desc) + (1 - edge.retention) * pi[desc]) *
                conditional(edge.child, desc) for desc in range(len(pi))
            )
        return value

    return sum(mass * conditional(root, symbol) for symbol, mass in enumerate(pi))


def advance_masks(lengths, x):
    offered = sum(1 << i for i, k in enumerate(x) if k < lengths[i])
    mask = offered
    while mask:
        yield mask
        mask = (mask - 1) & offered


def merge_column(profiles, vertices, x, mask):
    out = [None] * vertices
    for g, profile in enumerate(profiles):
        if occupied(mask, g):
            for leaf, symbol in zip(profile.leaves, profile.columns[x[g]]):
                out[leaf] = symbol
    return tuple(out)


def pin_check(x, mask, pins):
    for ends in pins:
        membership = [occupied(mask, g) and x[g] == c for g, c in ends]
        if any(membership) and not all(membership):
            return False
    return True


def consume(x, mask):
    return tuple(count + occupied(mask, i) for i, count in enumerate(x))


def exterior_steps(lengths, prefix, suffix):
    prefix_end = (0,) * len(lengths)
    fixed = {}
    for mask in prefix:
        fixed[prefix_end] = mask
        prefix_end = consume(prefix_end, mask)
    suffix_start = lengths
    for mask in reversed(suffix):
        suffix_start = tuple(count - occupied(mask, i) for i, count in enumerate(suffix_start))
        fixed[suffix_start] = mask
    if any(a > b for a, b in zip(prefix_end, suffix_start)):
        raise ValueError("Fixed prefix and suffix consume overlapping profile columns")
    return fixed, suffix_start


def exact_merge(profiles, vertices, root, edges, pi, pins=(), rules=Rules(), *,
                root_scale=F(1), root_mass=None, prescribed_masks=None,
                fixed_prefix=(), fixed_suffix=()):
    """Return the exact best score, a profile path and an occupied-node traceback.

    Root weight is root_scale^n times root_mass[n] if that table is supplied.
    Pins are groups of (profile index, column index) that must advance together.
    Fixed exterior columns are represented by profile advancement masks.
    """
    lengths = tuple(len(p.columns) for p in profiles)
    plan = tuple(prescribed_masks) if prescribed_masks is not None else None
    leaves = tuple(leaf for p in profiles for leaf in p.leaves)
    if (len(set(leaves)) != len(leaves) or
            set(leaves) != set(range(vertices)) - {edge.parent for edge in edges}):
        raise ValueError("The profiles must partition the tree leaves")
    if any(len(col) != len(p.leaves) or all(x is None for x in col)
           for p in profiles for col in p.columns):
        raise ValueError("Every profile column must be nonempty and have one entry per row")
    if any(not 0 < mask < 1 << len(profiles) for mask in (*fixed_prefix, *fixed_suffix)):
        raise ValueError("Fixed exterior masks must advance a nonempty subset of profiles")
    fixed, before_suffix = exterior_steps(lengths, fixed_prefix, fixed_suffix)
    options, leaf_bits = occupied_options(vertices, leaves, edges)
    start = (0,) * len(profiles)
    key0 = (0, (READY,) * len(edges), 0, 0)
    scores = {start: {key0: F(1)}}
    previous = {}

    @cache
    def prob(column):
        return column_probability(column, root, edges, pi)

    for x in product(*(range(n + 1) for n in lengths)):
        states = scores.get(x, {})
        if not states or x == lengths:
            continue
        for mask in advance_masks(lengths, x):
            if x in fixed and mask != fixed[x]:
                continue
            y = consume(x, mask)
            if x not in fixed and any(a > b for a, b in zip(y, before_suffix)):
                continue
            if not pin_check(x, mask, pins):
                continue
            column = merge_column(profiles, vertices, x, mask)
            col_score = prob(column)
            if not col_score:
                continue
            extant = sum(1 << v for v in leaves if column[v] is not None)
            destinations = scores.setdefault(y, {})
            for key, current in states.items():
                old, phases, root_count, step = key
                if plan is not None and (step == len(plan) or plan[step] != mask):
                    continue
                cut = (old & leaf_bits) != extant
                for anc in options[extant] if cut else (old,):
                    actions = tuple(2 * occupied(anc, e.parent) + occupied(anc, e.child) for e in edges)
                    candidates = (branch_next(e, ph, a, cut, rules)
                                  for e, ph, a in zip(edges, phases, actions))
                    root_present = occupied(anc, root)
                    next_count = root_count + root_present if root_mass is not None else 0
                    next_step = step + 1 if plan is not None else 0
                    base = current * col_score * (root_scale if root_present else 1)
                    for bundle in product(*candidates):
                        value = base * prod(weight for _, weight in bundle)
                        nxt = (anc, tuple(phase for phase, _ in bundle), next_count, next_step)
                        if value > destinations.get(nxt, 0):
                            destinations[nxt] = value
                            previous[y, nxt] = x, key, mask

    best, end_key = F(0), None
    for key, value in scores.get(lengths, {}).items():
        _, phases, root_count, step = key
        if plan is not None and step != len(plan):
            continue
        root_factor = root_mass.get(root_count, 0) if root_mass is not None else 1
        total = value * root_factor * prod(terminal(e, ph, rules) for e, ph in zip(edges, phases))
        if total > best:
            best, end_key = total, key
    path, annotation = [], []
    x, key = lengths, end_key
    while key is not None and x != start:
        annotation.append(key[0])
        x, key, mask = previous[x, key]
        path.append(mask)
    return best, tuple(reversed(path)), tuple(reversed(annotation))


def source_guard(current, proposal, annotate):
    """Use the unchanged fixed-parameter source scorer for replacement."""
    return proposal if annotate(proposal) > annotate(current) else current
