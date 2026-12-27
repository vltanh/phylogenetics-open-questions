"""Replay quartet checks and compare the finite counts in the manuscript."""

import argparse
import math
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
TABLES = [
    ("results17.txt", 5, 17, "--all-anchors"),
    ("results18.txt", 5, 18),
    ("results19unit.txt", 6, 19, "--unit-root"),
]


def output(*cmd):
    return subprocess.run([str(x) for x in cmd], cwd=ROOT, text=True, check=True,
                          stdout=subprocess.PIPE).stdout


def rows(text, first, limit):
    lines = [list(map(int, line.split())) for line in text.splitlines()]
    assert [line[0] for line in lines] == list(range(first, limit + 1))
    for k, shapes, assignments, nonedges, maxima in lines:
        assert shapes > 0 and assignments > 0
        assert nonedges == assignments * (2 ** (k - 1) - 2 * k + 2)
        assert 0 <= maxima <= nonedges
    return {line[0]: line[1:] for line in lines}


def manuscript():
    saved = [rows((HERE / name).read_text(), first, limit)
             for name, first, limit, *_ in TABLES]
    all_labels, weighted, unit = saved
    for k, (shapes, assignments, *_) in all_labels.items():
        assert assignments == shapes * math.comb(17, k)
    for k in weighted.keys() & unit.keys():
        assert weighted[k][0] == unit[k][0]
    text = (ROOT / "docs/paper.tex").read_text()
    body = text.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0].strip()
    expected = []
    for k in sorted(weighted.keys() | unit.keys()):
        entries = [k]
        for table in (weighted, unit):
            entries.extend(table[k][1:] if k in table else [None] * 3)
        expected.append(" & ".join(f"{v:,}" if v is not None else "" for v in entries) + r"\\")
    assert body.splitlines() == expected
    print("Manuscript table agrees with the finite records.", flush=True)


def reference(exe, size, first, mode):
    opts = ["--unit-root"] if mode == "--unit-root" else []
    direct = output(sys.executable, HERE / "reference.py", size, "--start", first, *opts)
    counts = rows(output(exe, first, size, mode), first, size)
    parsed = [tuple(map(int, re.findall(r"=(\d+)", line))) for line in direct.splitlines()]
    assert parsed == [(k, shapes, nonedges, maxima)
                      for k, (shapes, _, nonedges, maxima) in counts.items()]
    print(f"Direct and transformed counts agree through total {size} for {mode}.", flush=True)


def main():
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--quick", action="store_true", help="Use total nine for the direct comparison.")
    group.add_argument("--full", action="store_true", help="Replay each stored enumeration.")
    args = parser.parse_args()
    manuscript()
    assert output(sys.executable, HERE / "obstruction.py") == (HERE / "obstruction.txt").read_text()
    print("Weighted initialization, every rank and every dummy exclusion agree.", flush=True)
    output(sys.executable, ROOT / "lean/scripts/sync.py", "--check")
    scratch = Path.home() / ".local/state/agent-scratch"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch, prefix="qfm-") as build:
        exe = Path(build) / "qfm-check"
        output("c++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror", HERE / "exact.cpp",
               "-o", exe)
        size = 9 if args.quick else 12
        reference(exe, size, 6, "--unit-root")
        reference(exe, size, 5, "--all-anchors")
        if args.full:
            for name, *arguments in TABLES:
                assert output(exe, *arguments) == (HERE / name).read_text()
                print(f"Replayed {name}.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to verify these calculations.")
    main()
