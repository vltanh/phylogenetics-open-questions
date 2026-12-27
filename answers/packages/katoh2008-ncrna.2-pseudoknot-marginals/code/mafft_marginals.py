"""Run MAFFT 7.525 Q-INS-i with external base-pair marginals."""

import argparse
from fractions import Fraction
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

from ensemble import matching_marginals


CUTOFF = Fraction(1, 100)
PAIR_WEIGHTS = {"AU": 2, "UA": 2, "CG": 3, "GC": 3, "GU": 1, "UG": 1}


def fasta_rows(text):
    rows = [
        "".join(record.splitlines()[1:]).replace("-", "").upper().replace("T", "U")
        for record in text.split(">")[1:]
    ]
    if not rows or any(not row or set(row) - set("ACGUN") for row in rows):
        raise ValueError("expected nonempty RNA rows (A, C, G, U or N)")
    return rows


def bounded_span(sequence, span):
    weights = {
        (left, right): PAIR_WEIGHTS[sequence[left] + sequence[right]]
        for left in range(len(sequence))
        for right in range(left + 4, min(len(sequence), left + span + 1))
        if sequence[left] + sequence[right] in PAIR_WEIGHTS
    }
    return matching_marginals(len(sequence), weights)[1]


def read_marginals(sequence, triples):
    probabilities = {}
    total = [Fraction(0)] * len(sequence)
    for left, right, raw_probability in triples:
        probability = Fraction(str(raw_probability))
        if not (isinstance(left, int) and isinstance(right, int) and 0 <= left < right < len(sequence)):
            raise ValueError("expected zero-based indices 0 <= left < right < row length")
        if (left, right) in probabilities or not 0 <= probability <= 1:
            raise ValueError("duplicate pair or probability outside [0, 1]")
        probabilities[left, right] = probability
        total[left] += probability
        total[right] += probability
    if any(value > 1 for value in total):
        raise ValueError("partner probabilities at a residue sum to more than one")
    return probabilities


def write_hat4(rows, tables, out):
    for index, sequence in enumerate(rows):
        print(f">{index}", file=out)
        for (left, right), probability in sorted(tables[sequence].items()):
            if probability >= CUTOFF:
                print(left, right, format(float(probability), ".17g"), file=out)


def provide(arguments):
    parser = argparse.ArgumentParser(description="MAFFT 7.525 hat4 probability provider")
    parser.add_argument("-s", action="store_true", required=True)
    parser.add_argument("-C", required=True)
    parser.add_argument("-d", required=True)
    parser.add_argument("-i", type=Path, required=True)
    args = parser.parse_args(arguments)
    rows = fasta_rows(args.i.read_text())
    source = os.environ.get("PSEUDOKNOT_MAFFT_PROBABILITIES")
    raw = json.loads(Path(source).read_text(), parse_float=str) if source else None
    span = int(os.environ["PSEUDOKNOT_MAFFT_SPAN"])
    tables = {
        sequence: read_marginals(sequence, raw[sequence]) if raw is not None else bounded_span(sequence, span)
        for sequence in dict.fromkeys(rows)
    }
    write_hat4(rows, tables, sys.stdout)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("install_prefix", type=Path)
    parser.add_argument("input", type=Path)
    parser.add_argument("--scratch", type=Path, required=True)
    parser.add_argument("--probabilities", type=Path, help="JSON probability tables keyed by normalized RNA sequence")
    parser.add_argument("--span", type=int, default=8, help="maximum pair span in the built-in model")
    args = parser.parse_args()
    if args.span < 0:
        parser.error("--span must be nonnegative")

    prefix = args.install_prefix.resolve()
    source_binaries = prefix / "libexec/mafft"
    wrapper = prefix / "bin/mafft-qinsi"
    scratch = args.scratch.resolve()
    input_path = args.input.resolve()
    fasta_rows(input_path.read_text())
    with tempfile.TemporaryDirectory(prefix="pseudoknot-mafft-", dir=scratch) as directory:
        binaries = Path(directory) / "bin"
        binaries.mkdir()
        for binary in source_binaries.iterdir():
            if binary.name != "mccaskillwrap":
                (binaries / binary.name).symlink_to(binary)
        provider = binaries / "mccaskillwrap"
        command = shlex.join([sys.executable, str(Path(__file__).resolve()), "provide"])
        provider.write_text(f'#!/bin/sh\nexec {command} "$@"\n')
        provider.chmod(0o755)
        environment = {
            **os.environ,
            "MAFFT_BINARIES": str(binaries),
            "PSEUDOKNOT_MAFFT_SPAN": str(args.span),
            "TMPDIR": directory,
            "LC_ALL": "C",
        }
        environment.pop("PSEUDOKNOT_MAFFT_PROBABILITIES", None)
        if args.probabilities:
            environment["PSEUDOKNOT_MAFFT_PROBABILITIES"] = str(args.probabilities.resolve())
        version = subprocess.run(
            [str(wrapper), "--version"], env=environment, capture_output=True, text=True, check=True
        )
        if not (version.stdout + version.stderr).startswith("v7.525 "):
            raise ValueError("the probability interface is checked against MAFFT v7.525")
        print("Using pseudoknot-aware MAFFT probability provider.", file=sys.stderr)
        return subprocess.run([str(wrapper), "--thread", "0", str(input_path)], env=environment).returncode


if __name__ == "__main__":
    if sys.argv[1:2] == ["provide"]:
        provide(sys.argv[2:])
    else:
        sys.exit(main())
