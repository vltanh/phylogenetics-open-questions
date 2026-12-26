"""Independent exhaustive profile and branch-widget comparisons."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product

from solver import Edge, LengthLaw, Profile, Rules, column_probability, exact_merge, source_guard

PI = (F(1, 4),) * 4
GEOM = LengthLaw(decay=F(1, 2))
TABLE = LengthLaw(table=(F(1, 3), F(1, 2), F(1, 6)))


def make_edges(arcs, ins=GEOM, dele=GEOM):
    return tuple(Edge(a, b, F(1, 2), F(1, 4), F(1, 4), ins, dele) for a, b in arcs)


def extant_likelihood(column, vertices, edges):
    """Literal enumeration of every nucleotide at all vertices, including gaps."""
    score = F(0)
    for letters in product(range(4), repeat=vertices):
        if any(x is not None and x != letters[i] for i, x in enumerate(column)):
            continue
        value = PI[letters[0]]
        for edge in edges:
            a, b = letters[edge.parent], letters[edge.child]
            value *= edge.retention * (a == b) + (1 - edge.retention) * PI[b]
        score += value
    return score


def branch_brute(edge, alignment, cuts, rules):
    """Traverse original widgets after projecting a completed annotation."""
    pairs = []
    for col, present in enumerate(alignment):
        p, c = edge.parent in present, edge.child in present
        if p or c:
            pairs.append((p, c, col))
    n = len(pairs)

    def run_end(at, state):
        while at < n and pairs[at][:2] == state:
            at += 1
        return at

    def legal_event(a, b):
        first, last = pairs[a][2], pairs[b - 1][2]
        return (first in cuts and last + 1 in cuts
                and (not rules.common_lengths or last - first + 1 == b - a))

    @cache
    def widget(at):
        if at == n:
            return 1 - edge.insert
        insertion = pairs[at][:2] == (False, True)
        pos, w = at, 1 - edge.insert
        if insertion:
            pos = run_end(at, (False, True))
            if not legal_event(at, pos):
                return F(0)
            w = edge.insert * edge.insertion_length.weight(pos - at)
        if pos == n:
            return w
        if pairs[pos][:2] == (True, True):
            return w * (1 - edge.delete) * widget(pos + 1)
        end = run_end(pos, (True, False))
        possibilities = range(pos + 1, end + 1) if rules.split_deletions else (end,)
        return max((w * edge.delete * edge.deletion_length.weight(stop - pos) * widget(stop)
                    for stop in possibilities if legal_event(pos, stop)), default=F(0))

    return widget(0)


def all_profile_paths(lengths):
    def visit(pos):
        if pos == lengths:
            yield ()
            return
        allowed = [i for i, n in enumerate(pos) if n < lengths[i]]
        for amount in range(1, len(allowed) + 1):
            for group in combinations(allowed, amount):
                mask = sum(2 ** i for i in group)
                nxt = tuple(x + (i in group) for i, x in enumerate(pos))
                for tail in visit(nxt):
                    yield (mask,) + tail

    return visit((0,) * len(lengths))


def literal_columns(profiles, vertices, path):
    pos = [0] * len(profiles)
    columns = []
    for step in path:
        letters = [None] * vertices
        for g in range(len(profiles)):
            if step & (1 << g):
                row = profiles[g]
                for v, char in zip(row.leaves, row.columns[pos[g]]):
                    letters[v] = char
                pos[g] += 1
        columns.append(tuple(letters))
    return tuple(columns)


def respects_pins(profiles, path, pins):
    pos = [0] * len(profiles)
    consumed_at = {}
    for step_number, step in enumerate(path):
        for g in range(len(profiles)):
            if step & (1 << g):
                consumed_at[g, pos[g]] = step_number
                pos[g] += 1
    return all(len({consumed_at[key] for key in group}) == 1 for group in pins)


def connected(present, edges):
    start = next(iter(present))
    reached = {start}
    while True:
        more = {v for edge in edges for u, v in ((edge.parent, edge.child),
                                                   (edge.child, edge.parent))
                if u in reached and v in present}
        if not more - reached:
            return reached == present
        reached.update(more)


def brute_path(profiles, vertices, edges, path, rules, probability, root_scale, root_mass):
    columns = literal_columns(profiles, vertices, path)
    leaves = set(i for profile in profiles for i in profile.leaves)
    internal = sorted(set(range(vertices)) - leaves)
    extants = tuple(frozenset(i for i in leaves if col[i] is not None) for col in columns)
    cuts = {0, len(path)} | {i for i in range(1, len(path)) if extants[i] != extants[i - 1]}
    choices = []
    for S in extants:
        poss = []
        for k in range(len(internal) + 1):
            for subset in combinations(internal, k):
                present = S.union(subset)
                if connected(present, edges):
                    poss.append(present)
        choices.append(poss)

    def score(anc):
        if any(k not in cuts and anc[k - 1] != anc[k] for k in range(1, len(path))):
            return F(0)
        root_length = sum(0 in v for v in anc)
        likelihood = root_scale ** root_length
        if root_mass is not None:
            likelihood *= root_mass.get(root_length, 0)
        for edge in edges:
            likelihood *= branch_brute(edge, anc, cuts, rules)
        return likelihood

    alt = max((score(anc) for anc in product(*choices)), default=F(0))
    for column in columns:
        alt *= probability(column)
    return alt


def exact_comparisons():
    pair = tuple(Profile((leaf,), tuple((ch,) for ch in word))
                 for leaf, word in ((1, (0, 1)), (2, (1, 0))))
    triplet = (Profile((2, 3), ((0, None), (1, 1))), Profile((4,), ((0,), (1,))))
    third = (Profile((2,), ((0,),)), Profile((3,), ((1,),)), Profile((4,), ((0,),)))
    topologies = ((pair, 3, ((0, 1), (0, 2))), (triplet, 5, ((0, 1), (1, 2), (1, 3), (0, 4))),
                  (third, 5, ((0, 1), (1, 2), (1, 3), (0, 4))))
    optima = scores = 0
    for (profiles, vertices, arcs), law, flags, pin_mode, root_mode in product(
            topologies, (GEOM, TABLE), product((False, True), repeat=2), (False, True), (False, True)):
        edges = make_edges(arcs, law, law)
        rules = Rules(*flags)
        dims = tuple(len(p.columns) for p in profiles)
        pins = (((0, 0), (1, dims[1] - 1)),) if pin_mode else ()
        scale = F(3, 4)
        root_mass = {i: F(i + 1, 9) for i in range(sum(dims) + 1) if i % 2 == 0} if root_mode else None

        @cache
        def prob(column):
            value = extant_likelihood(column, vertices, edges)
            assert value == column_probability(column, 0, edges, PI)
            return value

        brute = {}
        for path in all_profile_paths(dims):
            if not respects_pins(profiles, path, pins):
                continue
            brute[path] = brute_path(profiles, vertices, edges, path, rules, prob, scale, root_mass)
            test = exact_merge(profiles, vertices, 0, edges, PI, pins, rules,
                               root_scale=scale, root_mass=root_mass, prescribed_masks=path)
            assert brute[path] == test[0], (vertices, flags, path, brute[path], test)
            if test[0]:
                assert test[1] == path
            scores += 1
        opt = exact_merge(profiles, vertices, 0, edges, PI, pins, rules,
                          root_scale=scale, root_mass=root_mass)
        assert opt[0] == max(brute.values(), default=0)
        assert not opt[0] or brute[opt[1]] == opt[0]
        optima += 1
    print(f"{optima} conditional optima and {scores} fixed-path scores matched exhaustive widget scoring")


def fixed_exterior_contract():
    profiles = (Profile((1,), ((2,), (0,), (1,), (3,))),
                Profile((2,), ((2,), (1,), (0,), (3,))))
    edges = make_edges(((0, 1), (0, 2)))
    @cache
    def prob(col):
        return extant_likelihood(col, 3, edges)
    rules = Rules()
    paths = [path for path in all_profile_paths((4, 4)) if path[0] == path[-1] == 3]
    scores = {path: brute_path(profiles, 3, edges, path, rules, prob, F(1), None)
              for path in paths}
    value, trace, _ = exact_merge(profiles, 3, 0, edges, PI,
                                   fixed_prefix=(3,), fixed_suffix=(3,))
    assert value == max(scores.values()) == scores[trace]
    print(f"Fixed-exterior optimum matched exhaustive scoring of {len(paths)} interior paths")


def gap_free_barrier():
    edges = make_edges(((0, 1), (0, 2)))
    for m in (2, 8, 9, 12, 16):
        left = (2, 2) + (0,) * m + (1,) * m + (3, 3)
        right = (2, 2) + (1,) * m + (0,) * m + (3, 3)
        profiles = (Profile((1,), tuple((x,) for x in left)),
                    Profile((2,), tuple((x,) for x in right)))
        pins = tuple(((0, i), (1, i)) for i in (0, 1, 2 * m + 2, 2 * m + 3))
        ungapped = (3,) * len(left)
        shifted = (3, 3) + (1,) * m + (3,) * m + (2,) * m + (3, 3)
        root_mass = {len(left): F(1)}
        full = exact_merge(profiles, 3, 0, edges, PI, pins, prescribed_masks=ungapped,
                           root_mass=root_mass)[0]
        alt = exact_merge(profiles, 3, 0, edges, PI, pins, prescribed_masks=shifted,
                          root_mass=root_mass)[0]
        assert alt / full == F(112, 81) ** m / 16
        best, trace, _ = exact_merge(profiles, 3, 0, edges, PI, pins, root_mass=root_mass)
        assert best >= max(full, alt) and respects_pins(profiles, trace, pins)
        if m >= 9:
            assert alt > full and best > full
        assert source_guard(ungapped, shifted, {ungapped: full, shifted: alt}.__getitem__) == (
            shifted if alt > full else ungapped)
    print("Pinned-flank block-shift ratio (112/81)^m/16 verified at five lengths")


def split_deletion_contract():
    edge = make_edges(((0, 1),), dele=LengthLaw(table=(F(1),)))[0]
    annotation = ({0}, {0}, {0, 1})
    cuts = set(range(4))
    assert branch_brute(edge, annotation, cuts, Rules(split_deletions=False)) == 0
    assert branch_brute(edge, annotation, cuts, Rules(split_deletions=True)) > 0
    print("A witnessed hole boundary permits a deletion split only under the explicit split rule")


def double_gap_contract():
    e = make_edges(((0, 1),))[0]
    annotated = ({0, 1}, {1}, set(), {1}, {0, 1})
    cuts = set(range(6))
    assert branch_brute(e, annotated, cuts, Rules(common_lengths=True)) == 0
    actual = branch_brute(e, annotated, cuts, Rules(common_lengths=False))
    assert actual == e.insert * e.insertion_length.weight(2) * (1 - e.insert)**2 * (1 - e.delete)**2
    print("Trimmed branch scores the full two-residue insertion across a double gap")


if __name__ == "__main__":
    exact_comparisons()
    gap_free_barrier()
    fixed_exterior_contract()
    double_gap_contract()
    split_deletion_contract()
