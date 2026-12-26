"""Compare the constructor and count with independent Fitch parsimony on every topology."""
from functools import cache
from itertools import combinations, combinations_with_replacement
from random import Random
from backbone import perfect
from construct import construct, compress, legal, groups, patterns


@cache
def trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    answer = []
    for size in range(1, len(labels)):
        for ll in combinations(labels, size):
            if labels[0] not in ll:
                continue
            rr = tuple(x for x in labels if x not in ll)
            answer.extend((l, r) for l in trees(ll) for r in trees(rr))
    return tuple(answer)


def convex(tree, character):
    def fitch(t):
        if isinstance(t, int):
            return {character[t]}, 0
        a, i = fitch(t[0])
        b, j = fitch(t[1])
        return (a & b or a | b), i + j + (not a & b)
    return fitch((0, tree))[1] == len(set(character)) - 1


def partitions(n, prefix=(0,)):
    if len(prefix) == n:
        yield prefix
    else:
        for s in range(max(prefix) + 2):
            yield from partitions(n, (*prefix, s))


def check_cuts(n, columns):
    ids = compress(n, columns)
    original = tuple(map(groups, columns))
    retained = tuple(original[i] for i in ids)
    r = max(map(len, original), default=1)
    fee = min(2**r, r**4)
    assert len(ids) <= fee + (1 + r * fee) * max(0, 2 * (n - r) - 1)
    for mask in range(1 << (n - 1)):
        side = {i for i in range(n) if mask >> i & 1}
        assert legal(original, side) == legal(retained, side), (columns, side, ids)


def validate(n, tree, columns):
    def leaves(t):
        if isinstance(t, int):
            return [t]
        assert len(t) == 2
        return leaves(t[0]) + leaves(t[1])
    assert sorted(leaves(tree)) == list(range(1,n))
    assert all(convex(tree, c) for c in columns)


def check_patterns():
    # State classes can overlap as sets of cells, including identical edges.
    rng = Random(369)
    for d in range(2, 9):
        n = 2*d
        which = list(range(d))*2
        for _ in range(50):
            columns = [tuple(rng.choices(range(d), k=n)) for _ in range(8)]
            profile = tuple(map(groups, columns))
            ids = patterns(profile, which)
            assert len(ids) <= d**4
            sub = tuple(profile[i] for i in ids)
            for mask in range(1 << (d - 1)):
                side = {x for x in range(n) if mask >> which[x] & 1}
                assert legal(profile, side) == legal(sub, side)
    # Enough states for the polynomial terminal rule in the constructor.
    labels = list(range(16))
    assert construct(16, [labels, [i % 2 for i in labels]]) is not None
    assert construct(16, [labels, [i % 2 for i in labels],
                          [(i // 2) % 2 for i in labels]]) is None
    print("Cell witnesses passed.")


def many_columns():
    n = 13
    columns = [tuple(sum(j <= i for j in breaks) for i in range(n))
               for breaks in combinations(range(2, n - 1), 4)]
    assert all(len(set(c)) == 5 for c in columns)
    assert len(compress(n, columns)) < len(columns)
    check_cuts(n, columns)
    validate(n, construct(n, columns), columns)
    validate(n, construct(n, ()), ())
    bad = [(0, 0, 1, 1), (0, 1, 0, 1)]
    assert construct(4, bad) is None
    print("Multistate profiles without a binary backbone passed.")


def run(exhaustive=False):
    rng = Random(1274)
    for n in (4, 5, 6, 7):
        cols = list(partitions(n))
        shapes = trees(tuple(range(1, n)))
        sets = {}
        def truth(c):
            if c not in sets:
                sets[c] = sum(1 << i for i,t in enumerate(shapes) if convex(t, c))
            return sets[c]
        if n <= 6:
            profiles = list(combinations_with_replacement(cols, 2))
            if exhaustive and n <= 5:
                profiles.extend(combinations_with_replacement(cols, 3))
        else:
            profiles = [tuple(rng.sample(cols, rng.randrange(1, 7))) for _ in range(320)]
        if exhaustive:
            profiles.extend(tuple(rng.choices(cols, k=rng.randrange(1, 3*n))) for _ in range(500))
        for profile in profiles:
            if exhaustive:
                check_cuts(n, profile)
            ok = (1 << len(shapes)) - 1
            for c in profile:
                ok &= truth(c)
            count, witness = perfect(n, profile)
            fast = construct(n, profile)
            assert (fast is not None) == bool(ok), (n,profile,fast,ok)
            if fast is not None:
                validate(n, fast, profile)
            assert count == ok.bit_count(), (n, profile, count, ok.bit_count())
            if count:
                validate(n, witness, profile)
            else:
                assert witness is None
        print(f"{n} taxa: {len(profiles)} profiles, {len(shapes)} possible topologies")
    # One forced split produces two independent nonbinary vertices.
    split = (0,)*3 + (1,)*4
    assert perfect(7,[split])[0] == 3*15
    assert perfect(7,[split]*200)[0] == 45
    print("Two-polytomy product and 200 repeated binary columns passed.")


if __name__ == "__main__":
    import sys
    run("--exhaustive" in sys.argv)
    check_patterns()
    many_columns()
