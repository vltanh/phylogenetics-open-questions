"""Independent exhaustive alignments, sharding invariance, and historical format replay."""

import argparse
import hashlib
from itertools import combinations, product
import json
from pathlib import Path
from random import Random
import re
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

from finish_oma import cost_file, decode, encode_problem, fasta, incumbent_masks


def all_alignments(words):
    lengths = tuple(map(len, words))

    def visit(prefix):
        if prefix == lengths:
            yield ()
            return
        available = tuple(i for i, (seen, length) in enumerate(zip(prefix, lengths))
                          if seen < length)
        for use in range(1, len(available) + 1):
            for rows in combinations(available, use):
                after = tuple(x + (i in rows) for i, x in enumerate(prefix))
                mask = sum(1 << row for row in rows)
                for remaining in visit(after):
                    yield (mask,) + remaining

    return visit((0,) * len(words))


def alignment_score(rows, opening, matrix, weights):
    result = 0
    for (i, j), weight in zip(combinations(range(len(rows)), 2), weights):
        earlier = ("#", "#")
        score = 0
        for a, b in zip(rows[i], rows[j]):
            score += matrix.get((a, b), 0)
            if (a == "-") != (b == "-"):
                if (a == "-", b == "-") != (earlier[0] == "-", earlier[1] == "-"):
                    score += opening
            earlier = a, b
        result += weight * score
    return result


def check_solver(solver, directory, words, opening, matrix, weights, workers=(1, 2, 4)):
    feasible = tuple(all_alignments(words))
    optimum = min(alignment_score(decode(words, path), opening, matrix, weights)
                  for path in feasible)
    problem = encode_problem(words, opening, matrix, weights)
    mask_file = directory / "incumbent.mask"
    mask_file.write_text(" ".join(map(str, feasible[-1])) + "\n")
    results = []
    for worker in workers:
        for extra in ([], [str(mask_file)]):
            result = subprocess.run([str(solver), str(worker), *extra], input=problem,
                                    capture_output=True, check=True, text=True)
            raw_score, masks, metrics = result.stdout.splitlines()
            score = int(raw_score)
            rows = decode(words, [int(mask) for mask in masks.split()])
            assert [row.replace("-", "") for row in rows] == list(words)
            assert score == optimum == alignment_score(rows, opening, matrix, weights)
            results.append((score, masks, metrics))
    assert len(set(results)) == 1, results
    return len(feasible), len(results)


def archived_fixtures(archive, checker, solver, directory):
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    assert digest == "1e254fd64c9278231cca0e745bd11b4182c37301f98acb5835f7d6e417465fe0"
    cases = [
        ("short2.seq", "unitAC.cost"),
        ("short3.seq", "unitAC.cost"),
        ("a3a.seq", "unitAC.cost"),
        ("q6.seq", "dayhoff.cost"),
    ]
    checked_paths = 0
    with tarfile.open(archive) as source:
        def read(member):
            with source.extractfile("oma/cpp/" + member) as found:
                return found.read().decode("ascii")

        text = read("gsa/Scores.cpp")
        table = re.search(r"const Score Scores::G\[2\]\[2\]\[2\]\[2\] =\s*\{(.*?)\}", text, re.S)
        actual = [int(value) for value in re.findall(r"^\s*([01]),", table[1], re.M)]
        assert actual == [
            int(c != d and (a, b) != (c, d)) for a, b, c, d in product(range(2), repeat=4)
        ]

        for sequences, cost in cases:
            raw_fasta = directory / sequences
            raw_fasta.write_text(read(f"xtest/{sequences}"))
            scores = directory / cost
            scores.write_text(read(f"xtest/{cost}"))
            names, words = zip(*fasta(raw_fasta))
            weights = list(range(1, len(words) * (len(words) - 1) // 2 + 1))
            weight_file = directory / "weights.txt"
            weight_file.write_text(" ".join(map(str, weights)) + "\n")
            initial = [word.ljust(max(map(len, words)), "-") for word in words]
            seed = directory / "seed.fa"
            seed.write_text("".join(f">{name}\n{row}\n" for name, row in zip(names, initial)))
            result = subprocess.run([sys.executable, "-B", str(checker), str(solver), "4",
                                     str(seed), str(scores), "--weights", str(weight_file)],
                                    capture_output=True, check=True, text=True)
            output = directory / "output.fa"
            output.write_text(result.stdout)
            fitted_names, fitted = zip(*fasta(output))
            assert fitted_names == names
            assert tuple(row.replace("-", "") for row in fitted) == words
            opening, matrix = cost_file(scores)
            paths = list(all_alignments(words))
            checked_paths += len(paths)
            assert alignment_score(fitted, opening, matrix, weights) == min(
                alignment_score(decode(words, path), opening, matrix, weights) for path in paths
            )
    return {"recorded_archive_cases": len(cases), "recorded_archive_paths": checked_paths,
            "historical_gap_transitions": len(actual)}


def main():
    arguments = argparse.ArgumentParser(description=__doc__)
    arguments.add_argument("solver", type=Path)
    arguments.add_argument("scratch", type=Path)
    arguments.add_argument("--archive", type=Path)
    args = arguments.parse_args()
    rng = Random(231337)
    matrix = {(a, b): 2 + (a != b)
              for a, b in product("-AB", repeat=2)}
    matrix["-", "-"] = 0
    suite = [
        (("", ""), 0, matrix, [1]),
        (("A", "", "AB"), 7, matrix, [5, 0, 9]),
        (("AA", "AA", "AA", "AA"), 0, {("-", "-"): 0}, [1] * 6),
    ]
    for index in range(120):
        rows = 2 + index % 3
        max_length = 3 if rows < 4 else 2
        words = tuple("".join(rng.choice("AB") for _ in range(rng.randrange(max_length + 1)))
                      for _ in range(rows))
        matrix = {(a, b): rng.randrange(-4, 8) for a, b in product("-AB", repeat=2)}
        matrix["-", "-"] = 0
        weights = [rng.randrange(5) for _ in combinations(range(rows), 2)]
        suite.append((words, rng.randrange(6), matrix, weights))
    paths = checks = 0
    args.scratch.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=args.scratch) as tmp:
        directory = Path(tmp)
        for instance in suite:
            paths_here, checks_here = check_solver(args.solver.resolve(), directory, *instance)
            paths += paths_here
            checks += checks_here
        problem = encode_problem(["A", "A"], 3, {}, [1])
        failure_count = 0
        invalid_masks = directory / "invalid.txt"
        for tokens in ("0", "7", "1", "1 1 2", "3 stray", "-4294967293"):
            invalid_masks.write_text(tokens + "\n")
            result = subprocess.run([str(args.solver.resolve()), "4", str(invalid_masks)],
                                    input=problem, capture_output=True, text=True)
            assert result.returncode == 1 and result.stderr
            failure_count += 1
        assert incumbent_masks(("A--", "-B-", "-B-")) == [1, 6]
        checker = Path(__file__).with_name("finish_oma.py")
        result = {"synthetic_instances": len(suite), "enumerated_paths": paths,
                  "solver_invocations": checks, "invalid_incumbents_rejected": failure_count}
        if args.archive:
            result.update(archived_fixtures(args.archive, checker, args.solver.resolve(), directory))
        print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
