"""Exhaustive matching checks and optional native Q-INS-i integration check."""

import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile

CODE = Path(__file__).resolve().parents[1] / "code"
sys.path.insert(0, str(CODE))
from ensemble import four_way, matching_marginals
from mafft_marginals import PAIR_WEIGHTS, fasta_rows


def direct_marginals(weights):
    edges = list(weights)
    partition = 0
    totals = defaultdict(int)
    for size in range(len(edges) + 1):
        for chosen in combinations(edges, size):
            if len({vertex for edge in chosen for vertex in edge}) != 2 * size:
                continue
            value = 1
            for edge in chosen:
                value *= weights[edge]
            partition += value
            for edge in chosen:
                totals[edge] += value
    return partition, {edge: Fraction(value, partition) for edge, value in totals.items() if value}


def check_ensembles():
    cases = 0
    for length in range(6):
        possibilities = list(combinations(range(length), 2))
        for mask in range(1 << len(possibilities)):
            weights = {edge: 1 for index, edge in enumerate(possibilities) if mask & (1 << index)}
            assert matching_marginals(length, weights) == direct_marginals(weights)
            cases += 1
    generator = random.Random(345)
    for _ in range(200):
        length = generator.randrange(5, 10)
        edges = list(combinations(range(length), 2))
        weights = {
            edge: Fraction(generator.randrange(5), generator.randrange(1, 5))
            for edge in generator.sample(edges, 10)
        }
        assert matching_marginals(length, weights) == direct_marginals(weights)
        cases += 1
    assert matching_marginals(4, {(0, 2): 3, (1, 3): 3}) == (
        16, {(0, 2): Fraction(3, 4), (1, 3): Fraction(3, 4)}
    )
    local = [[0, 0, Fraction(3, 4), 0], [0, 0, 0, Fraction(3, 4)],
             [Fraction(3, 4), 0, 0, 0], [0, Fraction(3, 4), 0, 0]]
    identity = [[int(i == j) for j in range(4)] for i in range(4)]
    assert [four_way(local, identity, local, i, i) for i in range(4)] == [Fraction(9, 16)] * 4
    print(f"{cases} exact partition and marginal comparisons with explicit enumeration")


def alignment_columns(text):
    return tuple("".join(record.splitlines()[1:]).upper()
                 for record in text.split(">")[1:])


def check_native(install, scratch):
    fixture = {
        "GCCUGGCGAAAAAAGCCAGGC": ((2, 14), (3, 18)),
        "GGGUGGUUUAGCACCAGCC": ((1, 7), (4, 17)),
        "CCGUAUUUGGAGUAUACGG": ((2, 14), (7, 15)),
        "GGGAAACCCGUAUUGGGUUUCCC": ((0, 17), (14, 22)),
    }
    for sequence, (first, second) in fixture.items():
        i, j = first
        k, l = second
        assert 0 <= i < k < j < l < len(sequence)
        assert all(sequence[left] + sequence[right] in PAIR_WEIGHTS for left, right in (first, second))
        partition, marginals = matching_marginals(len(sequence), {first: 3, second: 3})
        assert partition == 16 and all(value == Fraction(3, 4) for value in marginals.values())
    with tempfile.TemporaryDirectory(prefix="verify-pseudoknot-", dir=scratch) as directory:
        work = Path(directory)
        fasta = work / "rows.fa"
        fasta.write_text("".join(f">synthetic-{i}\n{row}\n" for i, row in enumerate(fixture)))
        table = work / "marginals.json"
        command = [
            sys.executable, str(CODE / "mafft_marginals.py"), str(install),
            str(fasta), "--scratch", directory,
        ]
        alignments = []
        for probability in ("3/4", "3/7"):
            table.write_text(json.dumps({
                row: [[left, right, probability] for left, right in edges]
                for row, edges in fixture.items()
            }))
            run = subprocess.run(
                [*command, "--probabilities", str(table)], capture_output=True, text=True, timeout=60
            )
            if run.returncode:
                raise RuntimeError(run.stderr)
            assert run.stderr.count("Loading 'hat4'") == 2
            assert fasta_rows(run.stdout) == list(fixture)
            alignments.append(alignment_columns(run.stdout))
        assert alignments[0] != alignments[1]
        model = subprocess.run([*command, "--span", "9"], capture_output=True, text=True, timeout=60)
        if model.returncode:
            raise RuntimeError(model.stderr)
        assert fasta_rows(model.stdout) == list(fixture)
        assert model.stderr.count("Loading 'hat4'") == 2
    print("3 MAFFT 7.525 Q-INS-i runs verified native hat4 load and the crossing-state score effect")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mafft-prefix", type=Path)
    parser.add_argument("--scratch", type=Path)
    options = parser.parse_args()
    if (options.mafft_prefix is None) != (options.scratch is None):
        parser.error("--mafft-prefix and --scratch are required together")
    check_ensembles()
    if options.mafft_prefix:
        check_native(options.mafft_prefix.resolve(), options.scratch.resolve())
