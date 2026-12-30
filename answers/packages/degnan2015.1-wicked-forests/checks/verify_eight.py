"""Cross-check unrestricted eight-leaf coverage using Lean and C++20."""

from ast import literal_eval
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


root = Path(__file__).resolve().parents[1]
lean = root / "lean"


def mixtures():
    src = (lean / "WickedForests/Defs.lean").read_text()
    items = src.split("def mixtures :", 1)[1].split(":=", 1)[1].split("def testMixture")[0]
    values = literal_eval(items.strip())
    lines = []
    for source, row in values:
        terms = [f"{weight} {index}" for weight, index in row]
        lines.append(f"{source} {len(row)} " + " ".join(terms))
    if not lines:
        raise RuntimeError("empty obstruction list")
    return "\n".join(lines) + "\n"


def check():
    subprocess.run(["lake", "build", "FullEight"], cwd=lean, check=True)
    result = subprocess.run([lean / ".lake/build/bin/FullEight"], cwd=lean,
                            env=dict(os.environ, LEAN_ABORT_ON_PANIC="1"),
                            text=True, check=True, stdout=subprocess.PIPE)
    rows = result.stdout.strip().splitlines()
    expected = "shape ranks candidates edges excluded"
    if not rows or rows[0] != expected:
        raise RuntimeError(result.stdout)
    scratch = lean / ".lake" / "coverage"
    scratch.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=scratch) as temp:
        binary = Path(temp) / "checker"
        compiler = os.environ.get("CXX", "c++")
        src = root / "checks/full_eight.cpp"
        subprocess.run([compiler, "-O3", "-Wall", "-Wextra", "-Werror", "-std=c++20",
                        src, "-o", binary], check=True)
        other = subprocess.run([binary], input=mixtures(), text=True, check=True,
                               stdout=subprocess.PIPE).stdout.strip().splitlines()
    if rows != other[1:-1]:
        raise RuntimeError("the enumeration tables differ")
    if other[0] != "species 135135 shapes 23" or len(rows) != 24:
        raise RuntimeError("incomplete shape or topology list")
    for k, row in enumerate(rows[1:]):
        i, ranks, vertices, edges, excluded = map(int, row.split())
        if i != k or excluded != (411568 if i == 15 else 0):
            raise RuntimeError(row)
        if ranks < 1 or edges > vertices * (vertices - 1) // 2:
            raise RuntimeError(row)
    if other[-1] != "All sixteen-member families excluded. Weighted tests 411568":
        raise RuntimeError("coverage summary mismatch")
    paper = (root / "docs/paper.tex").read_text()
    part = paper.split(r"\label{tab:coverage}", 1)[0].rsplit(r"\midrule", 1)[1]
    table = part.split(r"\bottomrule", 1)[0].strip().splitlines()
    printed = [" ".join(val.strip().replace(",", "")
                        for val in row.rstrip("\\").split("&")) for row in table]
    if rows[1:] != printed:
        raise RuntimeError("the printed shape table differs")
    print("\n".join(other))


if __name__ == "__main__":
    check()
