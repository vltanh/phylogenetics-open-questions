"""Compare robust anchor regrets with exhaustive placements and corrected strings."""

from functools import lru_cache
from itertools import product
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from robust import certify, render


@lru_cache
def paths(n, m):
    if n == 0 and m == 0:
        return ((),)
    choices = []
    if n and m:
        choices.extend(("M",) + suffix for suffix in paths(n - 1, m - 1))
    if n:
        choices.extend(("I",) + suffix for suffix in paths(n - 1, m))
    if m:
        choices.extend(("D",) + suffix for suffix in paths(n, m - 1))
    return tuple(choices)


def interpretation(path, opening, extension):
    targets = []
    j, gap = 0, 0
    previous = "M"
    for step in path:
        if step == "M":
            targets.append(j)
            j += 1
        else:
            gap -= extension if previous == step else opening
            if step == "I":
                targets.append(None)
            else:
                j += 1
        previous = step
    return tuple(targets), gap


def score(row, profile, targets, gaps):
    return gaps + sum(
        profile[column][letter] for column, letter in zip(targets, row) if column is not None
    )


def exhaustive(query, profile, alphabet, radius, opening, extension, reject, reference):
    placements = [interpretation(path, opening, extension) for path in paths(len(query), len(profile))]
    candidate_indices = [i for i, j in enumerate(reference.targets) if j is not None]
    worst = dict.fromkeys(candidate_indices)
    always = dict.fromkeys(candidate_indices, True)
    for row in product(alphabet, repeat=len(query)):
        if sum(a != b for a, b in zip(row, query)) > radius:
            continue
        reference_score = score(row, profile, reference.targets, reference.gaps)
        weights = [score(row, profile, targets, gaps) for targets, gaps in placements]
        optimum = max(reject, *weights)
        for i in worst:
            competitors = [
                value for (target, _), value in zip(placements, weights) if target[i] != reference.targets[i]
            ]
            best_omitting = max([reject, *competitors])
            advantage = best_omitting - reference_score
            if worst[i] is None or advantage > worst[i]:
                worst[i] = advantage
            always[i] = always[i] and best_omitting < optimum
    return worst, always


def plain_profile(row, alphabet, match=2, mismatch=-1):
    return [{letter: match if letter == site else mismatch for letter in alphabet} for site in row]


def enumeration_checks():
    generator = random.Random(8049)
    count = 0
    for _ in range(220):
        alphabet = generator.choice(("A", "AB", "ABC"))
        query = "".join(generator.choices(alphabet, k=generator.randint(0, 4)))
        profile = [
            {a: generator.randrange(-3, 6) for a in alphabet} for _ in range(generator.randint(0, 4))
        ]
        opening, extension = generator.randint(0, 3), generator.randint(0, 3)
        reject = generator.randint(-2, 3)
        for radius in (0, generator.randint(1, 4)):
            answer = certify(query, profile, alphabet, radius, opening, extension, reject)
            assert answer.placement.score == max(
                score(query, profile, *interpretation(path, opening, extension))
                for path in paths(len(query), len(profile))
            )
            expected, universal = exhaustive(
                query, profile, alphabet, radius, opening, extension, reject, answer.placement
            )
            assert answer.regret == expected
            assert all(universal[i] for i in answer.kept)
            if radius == 0:
                assert set(answer.kept) == {i for i, qualifies in universal.items() if qualifies}
            count += 1
    print(f"{count} comparisons with exhaustive corrected strings and alignment paths")


def overlay_checks():
    alphabet = "ABCDEFGHX"
    backbone = ["ABCDEFGH", "ABCDEFGH"]
    rows = ["BCDEFG", "ABCDXFGH", "XXXXXXXX"]
    profile = plain_profile(backbone[0], alphabet, match=4, mismatch=-4)
    certificates = [certify(row, profile, alphabet, 1, 3, 1) for row in rows]
    kept = [certificate.kept for certificate in certificates]
    assert kept[0] and kept[1] and not kept[2]
    output = render(backbone, rows, kept)
    assert [row.replace("-", "") for row in output] == backbone + rows
    private = [column for column in zip(*output) if all(symbol == "-" for symbol in column[:2])]
    assert all(sum(symbol != "-" for symbol in column) == 1 for column in private)
    assert len(output[0]) == len(backbone[0]) + sum(len(row) - len(anchors) for row, anchors in zip(rows, kept))
    without_last = render(backbone, rows[:-1], kept[:-1])
    restricted = ["".join(column) for column in zip(*[
        column[:-1] for column in zip(*output) if any(symbol != "-" for symbol in column[:-1])
    ])]
    assert without_last == restricted
    print("fragment, corrupted row, decoy, all-residue recovery and projection checks")


def conservative_witness():
    profile = [{"A": 3, "B": 4}, {"A": 2, "B": -2}, {"A": -4, "B": 5}]
    answer = certify("BBB", profile, "AB", 1, 3, 3)
    regret, universal = exhaustive("BBB", profile, "AB", 1, 3, 3, 0, answer.placement)
    assert answer.placement.targets == (0, 1, 2)
    assert universal[0] and regret[0] == answer.regret[0] == 2 and 0 not in answer.kept
    print("strictly conservative certificate witness verified")


if __name__ == "__main__":
    enumeration_checks()
    overlay_checks()
    conservative_witness()
