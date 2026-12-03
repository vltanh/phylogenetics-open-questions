"""Enumerate independent marked paths to check the exact normalized models."""

from fractions import Fraction as Q
from functools import cache
from itertools import product
import json
from pathlib import Path
from random import Random
import subprocess
import sys
from tempfile import TemporaryDirectory

from local_odds import (Affine, GeometricOdds, conditioned_normalizer,
                        joint_conditioned_normalizer, sequence_weight)


def path_info(i, j, ops):
    return i + sum(s != "Y" for s in ops), j + sum(s != "X" for s in ops)


@cache
def all_cores(m, n, ordered):
    cores = []
    for start_i, start_j in product(range(m), range(n)):
        for length in range(1, m + n):
            for middle in product("MXY", repeat=max(0, length - 2)):
                ops = "M" if length == 1 else "M" + "".join(middle) + "M"
                blocks = ops.split("M")
                if any(("YX" in b or (not ordered and "XY" in b)) for b in blocks):
                    continue
                i, j = path_info(start_i, start_j, ops)
                if i <= m and j <= n:
                    cores.append((start_i, start_j, ops))
    return tuple(cores)


@cache
def all_annotations(m, n, ordered, many):
    def chains(x, y):
        yield ()
        for i, j, ops in all_cores(m, n, ordered):
            if i >= x and j >= y:
                yield ((i, j, ops),)
                if many:
                    for tail in chains(*path_info(i, j, ops)):
                        if tail:
                            yield ((i, j, ops),) + tail
    return tuple(chains(0, 0))


def raw_weight(x, y, hits, substitutions, gap, theta):
    mass = theta**len(hits)
    for i, j, ops in hits:
        previous = None
        for op in ops:
            if op == "M":
                mass *= substitutions[x[i], y[j]]
            elif op == "X":
                mass *= gap.ext_x if previous == "X" else gap.open_x
            else:
                mass *= gap.ext_y if previous == "Y" else gap.open_y
            i += op != "Y"
            j += op != "X"
            previous = op
    return mass


def generator_mass(x, y, hits, law):
    count = len(hits)
    h_geom = law.v ** count / law.normalizer
    result = h_geom
    i = j = 0
    stop = law.repeat[None]
    r = sum(law.match.values())

    def spacer(i, j, k, l):
        mass = 1 / law.spacer_mass
        for a in x[i:k]:
            mass *= law.ax * law.px[a]
        for b in y[j:l]:
            mass *= law.ay * law.py[b]
        return mass

    for k, l, ops in hits:
        result *= spacer(i, j, k, l)
        i, j = k, l
        blocks = ops[1:].split("M")
        assert blocks[-1] == ""
        result *= law.match[x[i], y[j]] / r
        i += 1
        j += 1
        for block in blocks[:-1]:
            key = "".join(c for c in "XY" if c in block)
            result *= law.repeat[key]
            for c in key:
                length = block.count(c)
                if c == "X":
                    result *= (1 - law.bx) * law.bx**(length - 1)
                    for a in x[i:i + length]:
                        result *= law.px[a]
                    i += length
                else:
                    result *= (1 - law.by) * law.by**(length - 1)
                    for b in y[j:j + length]:
                        result *= law.py[b]
                    j += length
            result *= law.match[x[i], y[j]] / r
            i += 1
            j += 1
        result *= stop
    return result * spacer(i, j, len(x), len(y))


def strings(n):
    return ("".join(p) for p in product("AW", repeat=n))


def mass(word, p):
    result = Q(1)
    for c in word:
        result *= p[c]
    return result


def verify():
    px, py = {"A": Q(2, 5), "W": Q(3, 5)}, {"A": Q(3, 4), "W": Q(1, 4)}
    weights = {("A", "A"): Q(5, 2), ("A", "W"): Q(1, 3),
               ("W", "A"): Q(2, 3), ("W", "W"): Q(7, 3)}
    ax, ay, theta = Q(1, 3), Q(2, 5), Q(1, 5)
    checked_paths = checked_pairs = checked_conditionals = 0
    for ordered, many in product((False, True), repeat=2):
        gap = Affine(Q(1, 7), Q(1, 2), Q(1, 5), Q(1, 3), ordered)
        options = weights, gap, theta, many
        law = GeometricOdds(px, py, ax, ay, *options)
        for m, n in product(range(4), repeat=2):
            paths = all_annotations(m, n, ordered, many)
            fixed_pair_mass = Q(0)
            for x in strings(m):
                fixed_query_mass = Q(0)
                for y in strings(n):
                    brute = [raw_weight(x, y, hits, weights, gap, theta) for hits in paths]
                    assert sum(brute) == sequence_weight(x, y, *options)
                    assert max(brute) == sequence_weight(x, y, *options, maximize=True)
                    for w, hits in zip(brute, paths):
                        assert generator_mass(x, y, hits, law) == law.null_prob(x, y) * w / law.normalizer
                        checked_paths += 1
                    checked_pairs += 1
                    fixed_query_mass += sum(brute) * mass(y, py)
                assert fixed_query_mass == conditioned_normalizer(x, n, py, *options)
                fixed_pair_mass += fixed_query_mass * mass(x, px)
                checked_conditionals += 1
            assert fixed_pair_mass == joint_conditioned_normalizer(m, n, px, py, *options)
            checked_conditionals += 1
        rng = Random(82391)
        topologies = set()
        for _ in range(70):
            x, y, hits = law.sample(rng)
            previous = (0, 0)
            for i, j, ops in hits:
                assert i >= previous[0] and j >= previous[1]
                assert ops.startswith("M") and ops.endswith("M")
                previous = path_info(i, j, ops)
                assert previous[0] <= len(x) and previous[1] <= len(y)
            assert generator_mass(x, y, hits, law) == (
                law.null_prob(x, y) * raw_weight(x, y, hits, weights, gap, theta) / law.normalizer)
            topologies.add(bool(hits))
        assert topologies == {False, True}
    return checked_paths, checked_pairs, checked_conditionals


def verify_cutoffs():
    p = {"A": Q(1)}
    w = {("A", "A"): Q(1)}
    gap = Affine(Q(1, 16), Q(1, 2), Q(1, 16), Q(1, 2))
    ax, ay = Q(1, 2), Q(1, 2)
    law = GeometricOdds(p, p, ax, ay, w, gap, Q(1), False)
    threshold = 1 / (law.spacer_mass * law.core_mass)
    assert GeometricOdds(p, p, ax, ay, w, gap, threshold / 2).normalizer == 2
    for value, msg in [(threshold, "multiple hits"), (2 * threshold, "multiple hits"),
                       (Q(1), "Core score weights"), (Q(1), "single gap-run")]:
        bad_gap, bad_score = gap, w
        if msg == "Core score weights":
            bad_score = {("A", "A"): Q(4)}
        if msg == "single gap-run":
            bad_gap = Affine(Q(1, 16), Q(2), Q(1, 16), Q(1, 2))
        try:
            GeometricOdds(p, p, ax, ay, bad_score, bad_gap, value)
        except ValueError as error:
            assert msg in str(error)
        else:
            raise AssertionError(f"Missing divergence guard for {msg}")


def verify_candidate_cli():
    with TemporaryDirectory() as temporary:
        root = Path(temporary)
        targets = root / "targets.fa"
        ids = root / "candidate-ids.tsv"
        matrix = root / "matrix"
        background = root / "p.json"
        targets.write_text(">a test description\nA\nWA\n>b\nWWW\n>c\nAAAA\n")
        ids.write_text("b\na\na\n")
        matrix.write_text("# test matrix\n A W\nA 2 -3\nW -3 2\n")
        background.write_text('{"A":"3/5","W":"2/5"}\n')
        app = Path(__file__).with_name("local_odds.py")
        common = [sys.executable, str(app), "AWA"]

        def invoke(options):
            output = subprocess.run(common + options, check=True, capture_output=True, text=True)
            return json.loads(output.stdout)

        setup = ["--matrix", str(matrix), "--background", str(background), "--single"]
        results = invoke(["--targets-fasta", str(targets), "--candidate-ids", str(ids)] + setup)
        one = invoke(["AWA"] + setup)
        assert [row["id"] for row in results] == ["a", "b"]
        assert results[0]["forward_bits"] == one["forward_bits"]
        assert results[0]["viterbi_path_bits"] == one["viterbi_path_bits"]


if __name__ == "__main__":
    paths, pairs, conditionals = verify()
    verify_cutoffs()
    verify_candidate_cli()
    print(f"Verified {paths} annotated generator probabilities and {pairs} Forward/Viterbi scores")
    print(f"Verified {conditionals} finite normalizers, seeded generation, all three cutoffs, and candidate-list rescoring")
