"""Exhaustive reference comparisons for the patched legacy MSA binary."""

from itertools import combinations, product
from json import dumps
from pathlib import Path
from random import Random
import re
from subprocess import run
from sys import argv, executable as python
from tempfile import TemporaryDirectory


def alignments(lengths):
    choices = [mask for mask in product((0, 1), repeat=len(lengths)) if any(mask)]

    def visit(used, columns):
        if used == lengths:
            yield columns
            return
        for mask in choices:
            after = tuple(a + b for a, b in zip(used, mask))
            if all(a <= n for a, n in zip(after, lengths)):
                yield from visit(after, columns + (mask,))

    yield from visit((0,) * len(lengths), ())


def prefixes(path, width):
    coordinates = [tuple(0 for _ in range(width))]
    for mask in path:
        coordinates.append(tuple(a + b for a, b in zip(coordinates[-1], mask)))
    return coordinates


def quasi_score(words, path, score, opening, mode, weights, *, reset_at=()):
    positions = prefixes(path, len(words))
    row_count = len(words)
    previous = (1,) * row_count
    total = 0
    for prefix, mask in zip(positions, path):
        if prefix in reset_at:
            previous = (1,) * row_count
        column = tuple(words[i][at] if take else "-" for i, (at, take) in enumerate(zip(prefix, mask)))
        for (i, j), pair_weight in weights.items():
            a, b = mask[i], mask[j]
            end_i = prefix[i] in (0, len(words[i]))
            end_j = prefix[j] in (0, len(words[j]))
            if mode == "free" and ((a and not b and end_j) or (b and not a and end_i)):
                continue
            value = score[column[i], column[j]]
            charge_opening = a != b and (a, b) != (previous[i], previous[j])
            if mode == "legacy" and (end_i or end_j):
                charge_opening = False
            total += pair_weight * (value + opening * charge_opening)
        previous = mask
    return total


def step_boxes(path, lengths, sites):
    """Test the edge cap condition independently of whole-path cut membership."""
    coordinates = tuple(prefixes(path, len(lengths)))
    cuts = (coordinates[0], *sites, lengths)
    return all(
        any(all(a <= b <= c <= d for a, b, c, d in zip(lo, before, after, hi))
            for lo, hi in zip(cuts, cuts[1:]))
        for before, after in zip(coordinates, coordinates[1:])
    )


def write_inputs(directory, words, sites, score, opening):
    (directory / "rows.fa").write_text(
        "".join(f">row{i + 1}\n{word}\n" for i, word in enumerate(words))
    )
    (directory / "cuts.txt").write_text(
        "".join(" ".join(map(str, point)) + "\n" for point in sites)
    )
    (directory / "cost.txt").write_text(
        str(opening) + "\n" + "".join(
            f"{x} {y} {score[x, y]}\n" for x, y in score if x <= y
        )
    )


def actual_run(executable, directory, mode, words, *, weighted=False):
    flags = () if mode == "legacy" else ("-g",) if mode == "charged" else ("-t",)
    bias = () if weighted else ("-b",)
    command = (str(executable), "-o", *bias, "-z", "cuts.txt", *flags, "-c", "cost.txt", "rows.fa")
    trial = run(command, cwd=directory, check=True, capture_output=True, text=True, timeout=10)
    assert trial.stdout.count("Optimal Multiple Alignment") == 1
    body = trial.stdout.split("Optimal Multiple Alignment  ***\n\n", 1)[1]
    blocks = re.match(r"([ACG-]+\n)+(?:\n([ACG-]+\n)+)*", body)[0].splitlines()
    grouped = [line for line in blocks if line]
    rows = ["".join(grouped[i::len(words)]) for i in range(len(words))]
    assert [row.replace("-", "") for row in rows] == list(words)
    path = tuple(tuple(int(a != "-") for a in column) for column in zip(*rows))
    score = int(re.search(r"^Alignment cost: (\d+)", trial.stdout, re.M)[1])
    pair_weights = {}
    for i, j, _, weight in re.findall(r"^\s*(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s*$", trial.stdout, re.M):
        pair_weights[int(i) - 1, int(j) - 1] = int(weight)
    assert set(pair_weights) == set(combinations(range(len(words)), 2))
    return score, path, rows, pair_weights


def matrix(mismatch, gap):
    return {(a, b): 0 if a == b else gap if "-" in (a, b) else mismatch
            for a in "ACG-" for b in "ACG-"}


def verify(executable, directory):
    random = Random(199703)
    total = 0
    path_count = 0
    weighted_count = 0
    unsliced_count = 0
    for trial in range(150):
        width = 2 + trial % 2
        words = tuple("".join(random.choices("ACG", k=random.randrange(1, 4))) for _ in range(width))
        lengths = tuple(map(len, words))
        paths = list(alignments(lengths))
        possible = prefixes(random.choice(paths), width)[1:-1]
        sites = tuple(point for point in possible if random.randrange(3) != 0)
        allowed = []
        for path in paths:
            present = set(sites).issubset(prefixes(path, width))
            assert present == step_boxes(path, lengths, sites)
            if present:
                allowed.append(path)
        path_count += len(paths)
        scoring = matrix(mismatch=random.randrange(1, 8), gap=random.randrange(1, 4))
        opening = random.randrange(5)
        write_inputs(directory, words, sites, scoring, opening)
        weighted = width == 3 and trial % 5 == 0
        for mode in ("legacy", "charged", "free"):
            value, path, _, weights = actual_run(executable, directory, mode, words, weighted=weighted)
            assert set(sites).issubset(prefixes(path, width))
            assert value == quasi_score(words, path, scoring, opening, mode, weights)
            assert value == min(quasi_score(words, p, scoring, opening, mode, weights) for p in allowed)
            total += 1
            weighted_count += weighted
        if trial % 5 == 0:
            (directory / "cuts.txt").write_text("")
            (directory / "eps.txt").write_text("50 " * (width * (width - 1) // 2))
            for mode in ("legacy", "charged"):
                original = run(
                    (str(executable), "-o", "-b", *(("-g",) if mode == "charged" else ()),
                     "-c", "cost.txt", "-e", "eps.txt", "rows.fa"),
                    cwd=directory, check=True, capture_output=True, text=True, timeout=10
                )
                historical = int(re.search(r"^Alignment cost:\s*(\d+)", original.stdout, re.M)[1])
                value, _, _, _ = actual_run(executable, directory, mode, words)
                assert historical == value
                unsliced_count += 1

    examples = []
    for words, sites in [(("AC", "AC"), ((1, 0),)), (("ACCA", "AA"), ((2, 1),))]:
        cost = matrix(12, 1)
        write_inputs(directory, words, sites, cost, 5)
        result = {}
        for mode in ("legacy", "charged", "free"):
            value, path, rows, weights = actual_run(executable, directory, mode, words)
            reset = quasi_score(words, path, cost, 5, mode, weights, reset_at=sites)
            result[mode] = {"cost": value, "rows": rows, "with_boundary_history_reset": reset}
        examples.append(result)
    assert [examples[0][mode]["cost"] for mode in ("legacy", "charged", "free")] == [2, 12, 0]
    assert examples[1]["charged"]["cost"] == 7
    assert examples[1]["charged"]["with_boundary_history_reset"] == 12

    generators = 0
    words = ("ACGAGA", "AGCACA", "ACGACA")
    write_inputs(directory, words, (), matrix(4, 2), 3)
    for limit in (1, 2, 3):
        generator = Path(__file__).with_name("propose_slices.py").resolve()
        proposals = run((python, str(generator), "rows.fa", "--limit", str(limit)), cwd=directory,
                        check=True, capture_output=True, text=True, timeout=10).stdout
        coordinates = tuple(tuple(map(int, line.split())) for line in proposals.splitlines())
        assert coordinates
        (directory / "cuts.txt").write_text(proposals)
        _, path, _, _ = actual_run(executable, directory, "legacy", words)
        assert set(coordinates).issubset(prefixes(path, 3))
        generators += 1

    (directory / "rows.fa").write_text(">first\nAC\n>second\nAC\n")
    bad_inputs = ("0 0\n", "2 2\n", "0 1\n1 0\n", "2 3\n", "0 1 2\n", "0\n", "1x 0\n")
    for bad in bad_inputs:
        (directory / "cuts.txt").write_text(bad)
        result = run((str(executable), "-o", "-z", "cuts.txt", "rows.fa"),
                     cwd=directory, capture_output=True, text=True, timeout=10)
        assert result.returncode != 0 and "Optimal Multiple Alignment" not in result.stdout
    return {"patched_binary_comparisons": total, "weighted_binary_comparisons": weighted_count,
            "empty_cut_compatibility_comparisons": unsliced_count, "paths_checked": path_count,
            "generator_pipeline_runs": generators, "invalid_site_files": len(bad_inputs), "examples": examples}


if __name__ == "__main__":
    if len(argv) != 3:
        raise SystemExit("usage: verify.py patched-msa-binary scratch-directory")
    with TemporaryDirectory(prefix="msa-slices-check-", dir=argv[2]) as temporary:
        print(dumps(verify(Path(argv[1]).resolve(), Path(temporary)), indent=2))
