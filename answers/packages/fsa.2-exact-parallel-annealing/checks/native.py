"""Check accepted contractions in the FSA 1.15.9 ratio-mode executable."""

import json
import re
import subprocess
import sys
from fractions import Fraction
from itertools import combinations, product
from math import isclose
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from anneal import parallel_anneal, score, sequential_anneal


def fixture(fsa, path, sequences, match):
    indexed = tuple(tuple((i, j) for j in range(len(seq))) for i, seq in enumerate(sequences))
    fasta = path / "input.fasta"
    posterior = path / "input.probs"
    fasta.write_text("".join(f">r{i}\n{seq}\n" for i, seq in enumerate(sequences)))
    lines = []
    terms = {}
    for a, b in combinations(indexed, 2):
        gaps_a = {x: 1 - sum(match.get((x, y), 0) for y in b) for x in a}
        gaps_b = {y: 1 - sum(match.get((x, y), 0) for x in a) for y in b}
        for x, y in product(a, b):
            weight = match.get((x, y), 0)
            terms[x, y] = 2 * weight, gaps_a[x] + gaps_b[y]
            if weight:
                lines.append((x, y, weight))
        lines.extend((x, (b[0][0], -1), gap) for x, gap in gaps_a.items())
        lines.extend(((a[0][0], -1), y, gap) for y, gap in gaps_b.items())
    posterior.write_text("".join(f"{x} ~ {y} => {float(weight)}\n" for x, y, weight in lines))
    _, exact = sequential_anneal(indexed, terms)
    _, batched, widths = parallel_anneal(indexed, terms)
    assert batched == exact
    run = subprocess.run([
        fsa, "--nolearngap", "--nolearnemit-bypair", "--noanchored", "--refinement", "0",
        "--gapfactor", "1", "--load-probs", posterior, "--log", "ANNEALING_VERBOSE", fasta,
    ], cwd=path, capture_output=True, text=True, check=True)
    native = []
    for line in run.stderr.splitlines():
        if line.startswith("Added edge: "):
            positions = {(int(i), int(j)) for i, j in re.findall(r"\((\d+), (\d+)\)", line)}
            weight = float(line.split("weight = ")[1])
            native.append((positions, weight))
    assert len(native) == len(exact)
    for (positions, weight), move in zip(native, exact, strict=True):
        assert positions == set().union(*map(set, move))
        assert isclose(weight, float(score(terms, *move)), rel_tol=1e-5)
    return {"native_trace_weights": [w for _, w in native], "exact_batch_widths": widths}


def main(fsa):
    version = subprocess.check_output([fsa, "--version"], text=True)
    assert "1.15.9" in version
    diagonal = {((0, i), (1, i)): Fraction(n, 16) for i, n in enumerate((14, 13, 12, 11))}
    inclusion = tuple(Fraction(n, 16) for n in (15, 14, 13, 12))
    growth = {((i, 0), (j, 0)): inclusion[i] * inclusion[j] for i, j in combinations(range(4), 2)}
    with TemporaryDirectory(prefix="fsa-posterior-fixtures-") as name:
        path = Path(name)
        diagonal_dir = path / "diagonal"
        growth_dir = path / "growth"
        diagonal_dir.mkdir()
        growth_dir.mkdir()
        print(json.dumps({
            "diagonal": fixture(fsa, diagonal_dir, ("ACGT", "ACGT"), diagonal),
            "dynamic_growth": fixture(fsa, growth_dir, ("A", "A", "A", "A"), growth),
        }, indent=2))


if __name__ == "__main__":
    main(str(Path(sys.argv[1]).resolve()))
