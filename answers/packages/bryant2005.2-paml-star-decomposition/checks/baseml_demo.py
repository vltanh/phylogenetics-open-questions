"""Run a BASEML executable on a deterministic approximation to the JC69 witness."""
from argparse import ArgumentParser
from decimal import Decimal
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path
import re
import subprocess

from verify import PENDANTS, STATES, TAXA


def kernel(fidelity, start, end):
    return (1 + (4 * (start == end) - 1) * fidelity) / 4


def distribution(single):
    # Each terminal cherry edge has fidelity single. The central edge has fidelity single**5.
    pendant = [Fraction(i, 10) for i in PENDANTS]
    counts = {}
    for pattern in product(STATES, repeat=len(TAXA)):
        def cherry(first, last):
            return tuple(sum(
                kernel(single, center, side) * prod(
                    kernel(pendant[i], side, pattern[i]) for i in (first, last)
                )
                for side in STATES
            ) for center in STATES)

        left_pair, right_pair = cherry(0, 1), cherry(4, 5)
        left = [left_pair[s] * kernel(pendant[2], s, pattern[2]) for s in STATES]
        right = [right_pair[s] * kernel(pendant[3], s, pattern[3]) for s in STATES]
        counts[pattern] = sum(
            left[a] * kernel(single**5, a, b) * right[b]
            for a, b in product(STATES, repeat=2)
        ) / 4
    assert sum(counts.values()) == 1
    return counts


def write_alignment(path, probabilities, nsites):
    expected = {pattern: nsites * prob for pattern, prob in probabilities.items()}
    counts = {pattern: int(value) for pattern, value in expected.items()}
    remainder = nsites - sum(counts.values())
    order = sorted(expected, key=lambda pattern: expected[pattern] - counts[pattern], reverse=True)
    for pattern in order[:remainder]:
        counts[pattern] += 1
    assert all(abs(counts[pattern] - expected[pattern]) < 1 for pattern in counts)
    with path.open("w") as handle:
        print(len(TAXA), nsites, file=handle)
        for i in TAXA:
            sequence = "".join("ACGT"[pattern[i]] * count for pattern, count in counts.items())
            assert len(sequence) == nsites
            print(f"T{i:<29}  {sequence}", file=handle)


def run(executable, work_dir, single, nsites, method, legacy):
    if not 0 < single < 1 or nsites < 1:
        raise ValueError("Specify a fidelity strictly between zero and one and a positive site count")
    work_dir.mkdir(parents=True, exist_ok=False)
    write_alignment(work_dir / "example.phy", distribution(single), nsites)
    (work_dir / "unused.trees").write_text("6 1\n(T0,T1,T2,T3,T4,T5);\n")
    version_options = "given_alpha = 1\n" if legacy else f"fix_alpha = 1\ncleandata = 1\nmethod = {method}\n"
    (work_dir / "baseml.ctl").write_text(f"""seqfile = example.phy
outfile = output.txt
treefile = unused.trees
noisy = 0
verbose = 1
runmode = 2
model = 0
Mgene = 0
clock = 0
alpha = 0
{version_options}""")
    with (work_dir / "stdout.txt").open("w") as log:
        subprocess.run([executable], cwd=work_dir, stdout=log, stderr=subprocess.STDOUT, check=True)
    output = (work_dir / "output.txt").read_text()
    score_pattern = r"\blnL\(.*?\):\s*(-?[0-9.]+)"
    stage_start = re.search(r"stage 0:.*?" + score_pattern, output, re.S)
    stage_one = re.search(r"stage 1:(.*?)(?:stage 2:|best tree:)", output, re.S)
    assert stage_start and stage_one
    star_score = Decimal(stage_start[1])
    candidates = re.split(r"S=\s*1:", stage_one[1])[1:]
    scores = [
        (Decimal(re.search(score_pattern, candidate)[1]), candidate.splitlines()[0])
        for candidate in candidates
    ]
    assert len(scores) == len(TAXA) * (len(TAXA) - 1) // 2
    winner, runner_up = sorted(scores, reverse=True)[:2]
    assert winner[0] > max(star_score, runner_up[0])
    final_tree = re.search(r"best tree:\s*(.*?)\s+lnL:", output)[1]
    print(f"First-stage winner {winner[1].strip()}")
    print(f"Returned tree {final_tree}")
    false_cherry = r"\(\s*2,?\s*3\s*\)"
    assert re.search(false_cherry, winner[1])
    assert re.search(false_cherry, final_tree)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("baseml", type=Path)
    parser.add_argument("work_dir", type=Path)
    parser.add_argument("--single", type=Fraction, default=Fraction(49, 50))
    parser.add_argument("--sites", type=int, default=300_000)
    parser.add_argument("--method", type=int, choices=(0, 1), default=0)
    parser.add_argument("--legacy-1-2", action="store_true")
    opts = parser.parse_args()
    run(opts.baseml.resolve(), opts.work_dir.resolve(), opts.single, opts.sites, opts.method, opts.legacy_1_2)
