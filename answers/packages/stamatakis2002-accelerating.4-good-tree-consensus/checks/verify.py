"""Check the published consensus step on a fixed synthetic alignment."""

import argparse
from collections import Counter
from pathlib import Path
import random
import re
import subprocess
import tempfile


def alignment():
    alphabet = "ACGT"
    rng = random.Random(41)
    sequences = [[] for _ in range(8)]

    def change(state, chance):
        if rng.random() >= chance:
            return state
        return rng.choice(alphabet.replace(state, ""))

    for _ in range(144):
        root = rng.choice(alphabet)
        groups = [change(root, chance) for chance in (.08, .17)]
        pairs = [change(groups[i // 2], chance)
                 for i, chance in enumerate((.11, .03, .09, .15))]
        for i, chance in enumerate((.26, .02, .24, .05, .19, .03, .18, .03)):
            sequences[i].append(change(pairs[i // 2], chance))
    return ["".join(sequence) for sequence in sequences]


def screen(program, workspace):
    sequences = alignment()
    rng = random.Random(4041)
    candidates = []
    for i in range(24):
        order = rng.sample(range(8), 8)
        rows = "".join(f"{f'taxon{i}':10}{sequences[i]}\n" for i in order)
        data = "8 144 G T F\nG 0 0\nT 2.0\n0.25 0.25 0.25 0.25\n" + rows
        output = workspace / f"run-{i}"
        output.mkdir()
        result = subprocess.run([program], input=data, cwd=output, text=True,
                                capture_output=True, check=True, timeout=20)
        score, = re.findall(r"^Ln Likelihood\s*=\s*(-?\d+\.\d+)", result.stdout, re.M)
        tree_file, = output.glob("treefile.*")
        candidates.append((float(score), tuple(order), tree_file.read_text().strip()))
    return [tree for _, _, tree in sorted(candidates, reverse=True)]


def splits(newick):
    # This parser only needs the fixed taxon names produced by these checks.
    tokens = iter(re.findall(r"[(),;]|taxon[0-9]", newick))
    descendants = []

    def collect(token):
        if token != "(":
            assert token.startswith("taxon")
            return {int(token[-1])}
        leaves = set()
        while True:
            leaves |= collect(next(tokens))
            separator = next(tokens)
            if separator == ")":
                break
            assert separator == ","
        descendants.append(leaves)
        return leaves

    taxa = collect(next(tokens))
    assert taxa == set(range(8)) and next(tokens) == ";"
    return frozenset(
        min(tuple(sorted(clade)), tuple(sorted(taxa - clade)), key=lambda side: (len(side), side))
        for clade in descendants if 1 < len(clade) < len(taxa) - 1
    )


def verify_consensus(program, workspace, label, trees, mode):
    profile = workspace / f"{label}.trees"
    profile.write_text("\n".join(trees) + "\n")
    subprocess.run([program, "-J", mode, "-z", profile, "-m", "GTRCAT", "-n", label],
                   cwd=workspace, text=True, capture_output=True, check=True, timeout=20)
    prefix = {"MR": "MajorityRule", "STRICT": "Strict"}[mode]
    result = workspace / f"RAxML_{prefix}ConsensusTree.{label}"
    observed = splits(result.read_text())
    counts = Counter(split for tree in trees for split in splits(tree))
    denominator = len(trees)
    if mode == "MR":
        expected = {split for split, count in counts.items() if 2 * count > denominator}
    else:
        expected = {split for split, count in counts.items() if count == denominator}
    assert observed == expected
    return observed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fastdnaml", type=Path)
    parser.add_argument("raxml", type=Path)
    parser.add_argument("scratch", type=Path, help="existing disk-backed directory")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=args.scratch) as name:
        workspace = Path(name).resolve()
        trees = screen(args.fastdnaml.resolve(), workspace)
        raxml = args.raxml.resolve()
        signatures = [splits(tree) for tree in trees]
        assert sorted(Counter(signatures).values()) == [1, 6, 17]
        assert signatures.count(signatures[0]) == 17
        consensus = {}
        for size in (3, 8, 24):
            consensus[size] = verify_consensus(raxml, workspace, f"prefix-{size}", trees[:size], "MR")
        strict = verify_consensus(raxml, workspace, "strict", trees, "STRICT")
        distinct = list(dict(zip(signatures, trees)).values())
        unique = verify_consensus(raxml, workspace, "distinct", distinct, "MR")
        assert consensus[3] == consensus[8] == consensus[24]
        assert consensus[24] - strict == {(0, 1, 3)} and strict == unique
        assert len(strict) == 4
    print("24 orders produced 3 topologies with multiplicities 17, 6, and 1.")
    print("RAxML and direct split counts agreed at prefixes 3, 8, and 24.")
    print("Split {0,1,3} has 17/24 run votes and 1/3 distinct-topology votes.")
    print("Strict consensus and distinct-topology majority both retain 4 splits.")


if __name__ == "__main__":
    main()
