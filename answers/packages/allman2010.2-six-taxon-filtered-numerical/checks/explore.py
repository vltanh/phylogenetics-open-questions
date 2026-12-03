"""Reproduce the exploratory closure for two and four states on six leaves."""

from itertools import product

from verify import LEAVES, SHAPES, informative, state_normal


def closure(k, splits):
    states = "012345"[:k]
    canonical = {word: state_normal(word) for word in map("".join, product(states, repeat=6))}
    known = {normal for word, normal in canonical.items() if informative(word)}
    missing = set(canonical.values()) - known
    all_leaves = frozenset(LEAVES)
    partitions = [frozenset(map(int, side)) for side in splits]
    rounds = []

    def join(side, left_word, right_word):
        return "".join(left_word[i] if i in side else right_word[i] for i in LEAVES)

    def is_known(word):
        return canonical[word] in known

    def compatible_tubes(target, side):
        for free in side:
            fixed = sorted(side - {free})
            for values in product(states, repeat=len(fixed)):
                template = list(target)
                for i, value in zip(fixed, values):
                    template[i] = value
                tube = []
                for state in states:
                    template[free] = state
                    word = "".join(template)
                    if not is_known(word):
                        break
                    tube.append(word)
                else:
                    yield tube

    def fillable(target):
        for side in partitions:
            lefts = list(compatible_tubes(target, side))
            if not lefts:
                continue
            for rights in compatible_tubes(target, all_leaves - side):
                if any(all(is_known(join(side, left, right)) for left in lefts_candidate for right in rights)
                       for lefts_candidate in lefts):
                    return True
        return False

    while found := {target for target in missing if fillable(target)}:
        rounds.append(len(found))
        known.update(found)
        missing.difference_update(found)
    return rounds, missing


if __name__ == "__main__":
    for shape, splits in SHAPES.items():
        rounds, missing = closure(2, splits)
        assert not rounds and len(missing) == 7
        rounds, missing = closure(4, splits)
        assert sum(rounds) == 22 and len(missing) == 20
        assert all(len(set(word)) == 4 for word in missing)
        print(f"{shape}: binary closure has no initial fill, four-state closure leaves {len(missing)} orbits")
