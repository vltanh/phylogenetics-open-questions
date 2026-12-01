"""Compare the constructor and count with independent Fitch parsimony on every topology."""
from functools import cache
from itertools import combinations, combinations_with_replacement
from random import Random
from backbone import perfect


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


def run():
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
        else:
            profiles = [tuple(rng.sample(cols, rng.randrange(1, 7))) for _ in range(320)]
        for profile in profiles:
            ok = (1 << len(shapes)) - 1
            for c in profile:
                ok &= truth(c)
            count, witness = perfect(n, profile)
            assert count == ok.bit_count(), (n, profile, count, ok.bit_count())
            if count:
                assert all(convex(witness, c) for c in profile)
            else:
                assert witness is None
        print(f"{n} taxa: {len(profiles)} profiles, {len(shapes)} possible topologies")
    # One forced split produces two independent nonbinary vertices.
    split = (0,)*3 + (1,)*4
    assert perfect(7,[split])[0] == 3*15
    assert perfect(7,[split]*200)[0] == 45
    print("Two-polytomy product and 200 repeated binary columns passed.")


if __name__ == "__main__":
    run()
