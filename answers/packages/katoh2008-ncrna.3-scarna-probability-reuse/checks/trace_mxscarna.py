"""Check the released X-INS-i SCARNA folding and pair-selection protocol."""

import argparse
from collections import Counter
from itertools import combinations
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile


ROWS = (
    "GCCUGGCGAAAAAAGCCAGGC",
    "GGGUGGUUUAGCACCAGCC",
    "CCGUAUUUGGAGUAUACGG",
    "GGGAAACCCGUAUUGGGUUUCCC",
    "GCCUGGCGAAAAAAGCCAGGC",  # Input records, including duplicates, have distinct slots.
    "GCGCUAGAAAGUAGCGC",
)


def fasta_rows(text):
    return [
        "".join(record.splitlines()[1:]).upper().replace("T", "U")
        for record in text.split(">")[1:]
    ]


def probability_blocks(text, *, raw_fold_output=False):
    blocks = []
    for line in text.splitlines():
        if line.startswith(">"):
            blocks.append({})
        else:
            left, right, probability = line.split()
            probability = float(probability)
            if not raw_fold_output or (int(left) < int(right) and probability >= 0.01):
                blocks[-1][f"{left} {right}"] = probability
    return blocks


def trace_mxscarna(arguments):
    mode = arguments[-2]
    sequences = fasta_rows(Path(arguments[-1]).read_text())
    data = {"mode": mode, "sequences": sequences}
    binary = os.environ["SCARNA_AUDIT_BINARY"]
    if mode == "-writebpp":
        result = subprocess.run([binary, *arguments], check=True, stdout=subprocess.PIPE)
        data["blocks"] = probability_blocks(result.stdout.decode("ascii"), raw_fold_output=True)
        sys.stdout.buffer.write(result.stdout)
    elif mode == "-readbpp":
        data["blocks"] = probability_blocks(Path("_bpp").read_text())
        subprocess.run([binary, *arguments], check=True)
    else:
        raise RuntimeError(f"unexpected MXSCARNA invocation: {arguments}")
    record = (json.dumps(data) + "\n").encode("ascii")
    descriptor = os.open(os.environ["SCARNA_TRACE_PATH"], os.O_WRONLY | os.O_CREAT | os.O_APPEND, 0o600)
    try:
        if os.write(descriptor, record) != len(record):
            raise OSError("incomplete trace write")
    finally:
        os.close(descriptor)


def check_run(install, binary_dir, work, size, threads):
    rows = ROWS[:size]
    work.mkdir()
    input_file = work / "input.fa"
    input_file.write_text("".join(f">synthetic-{index}\n{row}\n" for index, row in enumerate(rows)))
    trace = work / "trace.jsonl"
    environment = {
        **os.environ,
        "LC_ALL": "C",
        "MAFFT_BINARIES": str(binary_dir),
        "SCARNA_TRACE_PATH": str(trace),
        "SCARNA_AUDIT_BINARY": str(install / "libexec/mafft/mxscarnamod"),
        "TMPDIR": str(work),
    }
    result = subprocess.run(
        [
            str(install / "bin/mafft-xinsi"), "--scarnapair", "--mccaskill",
            "--thread", str(threads), "--threadit", "0", str(input_file),
        ],
        cwd=work, env=environment, text=True, capture_output=True, timeout=120,
    )
    if result.returncode != 0:
        raise RuntimeError(result.stderr)
    aligned = [row.replace("-", "") for row in fasta_rows(result.stdout)]
    assert Counter(aligned) == Counter(rows)
    records = [json.loads(line) for line in trace.read_text().splitlines()]
    writes = [record for record in records if record["mode"] == "-writebpp"]
    reads = [record for record in records if record["mode"] == "-readbpp"]
    assert Counter(tuple(record["sequences"]) for record in writes) == Counter((row,) for row in rows)
    assert Counter(tuple(record["sequences"]) for record in reads) == Counter(combinations(rows, 2))
    stored = {}
    for write in writes:
        (sequence,) = write["sequences"]
        (block,) = write["blocks"]
        assert stored.setdefault(sequence, block) == block
    assert any(stored.values()), "the check requires nonempty probability blocks"
    for read in reads:
        assert read["blocks"] == [stored[sequence] for sequence in read["sequences"]]
    print(f"N={size}, --thread {threads}: {len(writes)} folds, {len(reads)} pair reads")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("install_prefix", type=Path, help="private MAFFT installation")
    parser.add_argument("scratch", type=Path, help="directory for short-lived test files")
    args = parser.parse_args()
    install = args.install_prefix.resolve()
    scratch = args.scratch.resolve()
    with tempfile.TemporaryDirectory(prefix="mafft-trace-", dir=scratch) as directory:
        work = Path(directory)
        binary_dir = work / "bin"
        binary_dir.mkdir()
        for binary in (install / "libexec/mafft").iterdir():
            if binary.name != "mxscarnamod":
                (binary_dir / binary.name).symlink_to(binary)
        wrapper = binary_dir / "mxscarnamod"
        command = shlex.join([sys.executable, str(Path(__file__).resolve()), "trace"])
        wrapper.write_text(f'#!/bin/sh\nexec {command} "$@"\n')
        wrapper.chmod(0o755)
        for size in (2, 4, 6):
            for threads in (0, 2):
                check_run(install, binary_dir, work / f"run-{size}-{threads}", size, threads)


if __name__ == "__main__":
    if sys.argv[1:2] == ["trace"]:
        trace_mxscarna(sys.argv[2:])
    else:
        main()
