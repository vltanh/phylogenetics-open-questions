"""Verify the printed pivot certificate and exercise the exact star formulas."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LEAVES = tuple(range(6))
STATES = "012"
WORDS = tuple(map("".join, product(STATES, repeat=6)))
SHAPES = {
    "Path": ("01", "012", "45"),
    "Three cherries": ("01", "23", "45"),
}


def informative(word):
    return sum(count >= 2 for count in Counter(word).values()) >= 2


def state_normal(word):
    mapping = {}
    return "".join(str(mapping.setdefault(state, len(mapping))) for state in word)


def verify_certificate():
    paper = (ROOT / "docs/paper.tex").read_text()
    entries = re.findall(
        r"^(Path|Three cherries) & ([12]) & \\texttt\{([012]{6})\} & \$([0-5]+)\$ & "
        r"\\texttt\{([012*]{6})\}", paper, re.MULTILINE,
    )
    assert len(entries) == 12
    for shape, split_words in SHAPES.items():
        all_leaves = frozenset(LEAVES)
        splits = {frozenset(map(int, side)) for side in split_words}
        sides = splits | {all_leaves - side for side in splits}
        symmetries = [order for order in permutations(LEAVES)
                      if all(frozenset(order[i] for i in side) in sides for side in splits)]
        assert len(symmetries) == (8 if shape == "Path" else 48)
        orbit = {
            word: min(state_normal("".join(word[i] for i in order)) for order in symmetries)
            for word in WORDS
        }
        known = {orbit[word] for word in WORDS if informative(word)}
        remaining = set(orbit.values()) - known
        round_sizes = []
        for round_number in ("1", "2"):
            found = set()
            for shape_name, step, target, side, mask in entries:
                if shape_name != shape or step != round_number:
                    continue
                assert target in remaining - found
                side = frozenset(map(int, side))
                assert side in sides
                free = {i for i in LEAVES if mask[i] == "*"}
                assert len(free & side) == len(free - side) == 1

                def patched(value_left, value_right):
                    return "".join((value_left if i in side else value_right)
                                   if i in free else mask[i] for i in LEAVES)

                def join(left_word, right_word):
                    return "".join(left_word[i] if i in side else right_word[i] for i in LEAVES)

                pivot = [patched(a, b) for a, b in product(STATES, repeat=2)]
                row = [join(target, patched("0", b)) for b in STATES]
                column = [join(patched(a, "0"), target) for a in STATES]
                assert all(orbit[word] in known for word in pivot + row + column), (shape, target)
                found.add(target)
            known.update(found)
            remaining.difference_update(found)
            round_sizes.append(len(found))
        assert not remaining
        print(f"{shape}: {round_sizes} missing-word orbits completed by round")


def filtered_star(root, row0, row1):
    raw = {}
    for word in product((0, 1), repeat=6):
        if informative(word):
            raw[word] = sum(weight * prod(r if s else 1-r for r, s in zip(row, word))
                            for weight, row in ((root, row0), (1-root, row1)))
    total = sum(raw.values())
    return {word: value / total for word, value in raw.items()}


def verify_binary_fibre():
    laws = []
    determinants = []
    for r in (F(1, 3), F(3, 8), F(2, 5), F(5, 12)):
        a, b = F(1, 2)-r, F(1, 2)+1/(16*r)
        w = (b-F(1, 2))/(b-a)
        left, right = w/(a*(1-a))**2, (1-w)/((b*(1-b))**2)
        weight = left/(left+right)
        assert 0 < weight < 1 and 0 < a < b < 1
        assert w*a + (1-w)*b == F(1, 2)
        assert w*a*a + (1-w)*b*b == F(5, 16)
        determinants.append(b-a)
        laws.append(filtered_star(weight, (a,)*6, (b,)*6))
    assert laws.count(laws[0]) == len(laws)
    assert all(a < b for a, b in zip(determinants, determinants[1:]))
    print("GM2 star: four exact models have one conditional law and distinct determinants")


def verify_symmetric_anchors():
    for fidelities in ((F(1, 3),)*6, (F(1, 3),)*5 + (F(1, 5),),
                       (F(1, 3),)*4 + (F(1, 5), F(1, 2))):
        t = tuple((1-f)/(1+f) for f in fidelities)
        row0 = tuple((1-f)/2 for f in fidelities)
        row1 = tuple(1-q for q in row0)
        law = filtered_star(F(1, 2), row0, row1)
        recovered = set()
        for i, j in combinations(LEAVES, 2):
            anchors = set(LEAVES) - {i, j}
            ratios = {prod(t[a] for a in ones)/prod(t[a] for a in anchors - set(ones))
                      for ones in combinations(sorted(anchors), 2)}
            assert (len(ratios) > 1) == (len({fidelities[a] for a in anchors}) > 1)
            if len(ratios) > 1:
                recovered.update((i, j))
        if len(recovered) == 5:
            word0, word1 = (0, 0, 0, 1, 1, 0), (0, 0, 0, 1, 1, 1)
            ratio = t[0]**-1
            bias = (ratio-1)/(ratio+1)
            assert (law[word0]-law[word1])/(law[word0]+law[word1])/bias == fidelities[-1]
        elif not recovered:
            assert law[(0, 0, 0, 0, 1, 1)]/law[(0, 0, 0, 1, 1, 1)] == (t[0]+1/t[0])/2
        else:
            assert len(recovered) == 6
    print("M2 star: exact balanced-anchor and all-equal formulas checked")


if __name__ == "__main__":
    verify_certificate()
    verify_binary_fibre()
    verify_symmetric_anchors()
