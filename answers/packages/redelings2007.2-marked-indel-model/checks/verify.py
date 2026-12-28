#!/usr/bin/env python3
"""Exact synthetic checks for a finite marked abstract-word model."""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
import argparse
import json
from pathlib import Path


@dataclass(frozen=True)
class Edit:
    kind: str
    zone: int
    start: int
    length: int = 0
    text: str = ""
    source_zone: int = 0
    source_start: int = 0


def symbols(row):
    return tuple("".join(x for x, _, _ in zone) for zone in row)


def plain(word):
    origin = 0
    row = []
    for zone in word:
        row.append(tuple((x, origin + i, origin + i) for i, x in enumerate(zone)))
        origin += len(zone)
    return tuple(row)


def edit_row(row, edit, fresh_origin, fresh_birth):
    zone = row[edit.zone]
    start, length = edit.start, edit.length
    if edit.kind == "replace":
        _, origin, birth = zone[start]
        changed = zone[:start] + ((edit.text, origin, birth),) + zone[start + 1:]
    elif edit.kind == "delete":
        changed = zone[:start] + zone[start + length:]
    elif edit.kind == "fresh":
        inserted = tuple((x, fresh_origin + i, fresh_birth) for i, x in enumerate(edit.text))
        changed = zone[:start] + inserted + zone[start:]
    elif edit.kind in {"copy", "tandem"}:
        source = row[edit.source_zone][edit.source_start:edit.source_start + length]
        inserted = tuple((x, origin, fresh_birth) for x, origin, _ in source)
        changed = zone[:start] + inserted + zone[start:]
    else:
        raise ValueError(f"Unknown edit kind: {edit.kind}")
    return row[:edit.zone] + (changed,) + row[edit.zone + 1:]


def canonical(tableau):
    origins, births = {}, {}
    return tuple(tuple(tuple((x, origins.setdefault(o, len(origins)),
                              births.setdefault(b, len(births))) for x, o, b in zone)
                       for zone in row) for row in tableau)


def marked_edit(tableau, row_index, edit):
    existing = [token for row in tableau for zone in row for token in zone]
    fresh_origin = max((o for _, o, _ in existing), default=-1) + 1
    fresh_birth = max((b for _, _, b in existing), default=-1) + 1
    new_row = edit_row(tableau[row_index], edit, fresh_origin, fresh_birth)
    return canonical(tableau[:row_index] + (new_row,) + tableau[row_index + 1:])


class Model:
    def __init__(self, masses):
        self.masses = masses
        self.actions = defaultdict(list)

    def pair(self, word, up, down, conductance):
        target = symbols(edit_row(plain(word), up, 100, 100))
        assert word != target and target in self.masses
        assert symbols(edit_row(plain(target), down, 100, 100)) == word
        assert conductance >= 0
        self.actions[word].append((up, target, conductance / self.masses[word]))
        self.actions[target].append((down, word, conductance / self.masses[target]))

    def uniformization_rate(self):
        exit_rates = (sum(rate for _, _, rate in actions) for actions in self.actions.values())
        return max(exit_rates, default=F(0))

    def visible_steps(self, word):
        for _, target, rate in self.actions[word]:
            yield target, rate

    def marked_steps(self, tableau, row_index):
        for edit, target, rate in self.actions[symbols(tableau[row_index])]:
            after = marked_edit(tableau, row_index, edit)
            assert symbols(after[row_index]) == target
            yield after, rate


def one_step(distribution, moves, uniformization_rate):
    result = defaultdict(F)
    for state, mass in distribution.items():
        total = F(0)
        for target, rate in moves(state):
            result[target] += mass * rate / uniformization_rate
            total += rate
        assert total <= uniformization_rate
        result[state] += mass * (1 - total / uniformization_rate)
    return {key: mass for key, mass in result.items() if mass}


def mixture(distribution, moves, rate, duration, cutoff):
    """Return the finite uniformization law conditioned on retaining its term."""
    if rate == 0 or duration == 0:
        return distribution, F(1)
    x = rate * duration
    power = distribution
    result = defaultdict(F, distribution)
    term, normalizer = F(1), F(1)
    for k in range(1, cutoff + 1):
        power = one_step(power, moves, rate)
        term *= x / k
        normalizer += term
        for state, mass in power.items():
            result[state] += term * mass
    next_term = term * x / (cutoff + 1)
    geometric = x / (cutoff + 2)
    assert geometric < 1
    exp_upper = normalizer + next_term / (1 - geometric)
    return {state: score / normalizer for state, score in result.items()}, normalizer / exp_upper


def word_marginal(distribution):
    result = defaultdict(F)
    for state, mass in distribution.items():
        result[tuple(symbols(row) for row in state)] += mass
    return dict(result)


def model_fixture(copied, extended):
    w1, w2 = ("p", "x"), ("p", "xx")
    levels = (w1, w2, ("p", "xxx"), ("p", "px"), ("p", "xxp")) if extended else (w1, w2)
    raw_mass = range(1, len(levels) + 1) if extended else (1, 1)
    masses = {word: F(n, sum(raw_mass)) for word, n in zip(levels, raw_mass, strict=True)}
    model = Model(masses)
    pop = Edit("delete", 1, 1, 1)
    model.pair(w1, Edit("fresh", 1, 1, text="x"), pop, (1 - copied) / 6)
    model.pair(w1, Edit("tandem", 1, 1, 1, source_zone=1), pop, copied / 6)
    if extended:
        model.pair(w2, Edit("tandem", 1, 2, 1, source_zone=1, source_start=1),
                   Edit("delete", 1, 2, 1), F(1, 10))
        model.pair(w1, Edit("copy", 1, 0, 1, source_zone=0),
                   Edit("delete", 1, 0, 1), F(1, 12))
        model.pair(w2, Edit("copy", 1, 2, 1, source_zone=0),
                   Edit("delete", 1, 2, 1), F(1, 14))
    return model, w1, w2


def verify_marks():
    model, w1, _ = model_fixture(F(2, 5), True)
    transition_checks = 0
    for word, other in product(model.masses, repeat=2):
        forward = sum(rate for target, rate in model.visible_steps(word) if target == other)
        reverse = sum(rate for target, rate in model.visible_steps(other) if target == word)
        assert model.masses[word] * forward == model.masses[other] * reverse
    for word in model.masses:
        for edit, target, rate in model.actions[word]:
            assert all(word[z] == target[z] for z in range(len(word)) if z == 0)
            # Other rows may contain equal words with wholly different ancestry.
            frozen = (((("p", 20, 80),), (("x", 21, 81),)),)
            annotated = plain(word)
            state = (annotated,) + frozen
            result = marked_edit(state, 0, edit)
            shifted = tuple(tuple(tuple((x, o + 200, b + 700) for x, o, b in zone)
                                  for zone in row) for row in state)
            assert canonical(result) == result == marked_edit(shifted, 0, edit)
            if edit.kind == "fresh":
                new = result[0][edit.zone][edit.start:edit.start + len(edit.text)]
                assert not {o for _, o, _ in new} & {o for zone in result[1] for _, o, _ in zone}
            assert rate > 0
            transition_checks += 1
    first = (plain(w1), plain(w1))
    copy = Edit("tandem", 1, 1, 1, source_zone=1)
    last = marked_edit(marked_edit(first, 0, copy), 1, copy)
    assert last[0][1][1][1] == last[1][1][1][1]
    assert last[0][1][1][2] != last[1][1][1][2]
    left = marked_edit(first, 0, Edit("copy", 1, 0, 1, source_zone=0))
    assert left[0][0][0][1] == left[0][1][0][1]
    assert left[0][0][0][2] != left[0][1][0][2]
    return transition_checks


def verify_tree():
    checks = 0
    for extended, copied in product((False, True), (F(1, 5), F(4, 5))):
        model, root, _ = model_fixture(copied, extended)
        rate = model.uniformization_rate()
        initial = canonical((plain(root), plain(root)))
        stem_time = F(1, 2)
        tip_times = (F(1, 3), F(1, 2), F(2, 3))
        dist, factor = mixture({initial: F(1)}, lambda state: model.marked_steps(state, 1),
                               rate, stem_time, 4)
        split = defaultdict(F)
        for rows, mass in dist.items():
            split[canonical((rows[0], rows[1], rows[1]))] += mass
        retained_lower = factor
        for i, time in enumerate(tip_times):
            split, factor = mixture(split, lambda state: model.marked_steps(state, i),
                                    rate, time, 4)
            retained_lower *= factor
        assert sum(split.values()) == 1 and 0 < retained_lower <= 1
        projected = word_marginal(split)
        stem, _ = mixture({root: F(1)}, model.visible_steps, rate, stem_time, 4)
        tip = {}
        for time, word in product(tip_times, model.masses):
            kernel, _ = mixture({word: F(1)}, model.visible_steps, rate, time, 4)
            tip[time, word] = kernel
        for a, b, c in product(model.masses, repeat=3):
            expected = tip[tip_times[0], root].get(a, 0) * sum(
                mass * tip[tip_times[1], anc].get(b, 0) * tip[tip_times[2], anc].get(c, 0)
                for anc, mass in stem.items())
            assert projected.get((a, b, c), 0) == expected
            checks += 1
    return checks


def verify_nonidentification():
    projected_once = None
    posteriors = []
    for rho in (F(1, 10), F(1, 3), F(2, 3), F(9, 10)):
        model, root, long = model_fixture(rho, False)
        rate = model.uniformization_rate()
        annotated = canonical((plain(root), plain(root)))
        dist, factor1 = mixture({annotated: F(1)}, lambda state: model.marked_steps(state, 0),
                                rate, F(1), 6)
        dist, factor2 = mixture(dist, lambda state: model.marked_steps(state, 1), rate, F(2), 7)
        observed = word_marginal(dist)
        if projected_once is None:
            projected_once = observed
        assert observed == projected_once
        b = observed[long, long]
        a = F(0)
        for state, mass in dist.items():
            if tuple(map(symbols, state)) != (long, long):
                continue
            assert state[0][1][1][2] != state[1][1][1][2]
            if state[0][1][1][1] == state[1][1][1][1]:
                a += mass
        assert a / b == rho ** 2
        retained = factor1 * factor2
        assert retained * a / (retained * b + 1 - retained) <= rho ** 2
        assert rho ** 2 <= (retained * a + 1 - retained) / (retained * b + 1 - retained)
        posteriors.append(str(a / b))
    return posteriors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh results.json")
    args = parser.parse_args()
    result = {
        "marked_transition_checks": verify_marks(),
        "tree_word_likelihood_checks": verify_tree(),
        "two_tip_homology_posteriors_at_equal_word_likelihood": verify_nonidentification(),
    }
    output = json.dumps(result, indent=2) + "\n"
    path = Path(__file__).with_name("results.json")
    if args.write:
        path.write_text(output)
    else:
        assert path.read_text() == output
    print(output, end="")


if __name__ == "__main__":
    main()
