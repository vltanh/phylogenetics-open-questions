"""Compare the pinned POA merge trace with literal binary Newick guides."""

import argparse
from itertools import permutations
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from mafft_poa import guide_edges, read_clustal, write_scores


def guides(order):
    if len(order) == 1:
        yield str(order[0]), [], frozenset(order)
        return
    for cut in range(1, len(order)):
        for left, lm, lc in guides(order[:cut]):
            for right, rm, rc in guides(order[cut:]):
                yield f"({left},{right})", lm + rm + [(lc, rc)], lc | rc


def run(poa, matrix, scratch):
    with TemporaryDirectory(dir=scratch) as directory:
        work = Path(directory).resolve()
        rows = ["ACDEACDE", "ACDEGCDE", "ACDFACDE", "ACDEACGE"]
        for n in range(2, len(rows) + 1):
            fasta = work / f"input-{n}.fa"
            fasta.write_text("".join(f">q{i}\n{row}\n" for i, row in enumerate(rows[:n], 1)))
            cases = (guide for order in permutations(range(1, n + 1)) for guide in guides(order))
            for case, (newick, joins, _) in enumerate(cases):
                scores = work / f"scores-{n}-{case}.tsv"
                output = work / f"output-{n}-{case}.aln"
                write_scores(scores, guide_edges(newick + ";", n))
                trial = subprocess.run(
                    [str(poa), "-read_fasta", str(fasta), "-do_global", "-do_progressive",
                     "-read_pairscores", str(scores), "-preserve_seqorder", "-clustal",
                     str(output), str(matrix)],
                    cwd=work, check=True, text=True, capture_output=True,
                )
                active = {i - 1: frozenset((i,)) for i in range(1, n + 1)}
                actual = []
                for old, keep in re.findall(r"^Fusing cluster (\d+) .* --> (\d+) ",
                                            trial.stderr, re.MULTILINE):
                    a, b = int(old), int(keep)
                    actual.append(frozenset((active[a], active[b])))
                    active[b] |= active.pop(a)
                expected = [frozenset((left, right)) for left, right in joins]
                assert actual == expected, newick
                read_clustal(output, rows[:n])
    print("Native POA follows the supplied binary guides and preserves the input words.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--poa", type=Path, required=True)
    parser.add_argument("--matrix", type=Path, required=True)
    parser.add_argument("--scratch", type=Path, required=True)
    args = parser.parse_args()
    args.scratch.mkdir(parents=True, exist_ok=True)
    run(args.poa.resolve(), args.matrix.resolve(), args.scratch.resolve())
