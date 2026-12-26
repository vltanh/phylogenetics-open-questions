"""Optional comparison using the upstream C assembly and FNJ cliques."""

from pathlib import Path
from random import Random
import re
import subprocess
import sys

from check import additive, random_tree, splits, topology
from inc_fnj import add_edge, disjoint_cliques, fnj, minimum_spanning_order, reconstruct


def to_newick(tree, n):
    root = next(a for a in tree if a >= n)

    def part(a, parent):
        if a < n:
            return f"T{a}:1"
        return "(" + ",".join(part(b, a) for b in sorted(tree[a]) if b != parent) + "):1"

    return part(root, None).removesuffix(":1") + ";\n"


def from_newick(value):
    tokens = iter(re.findall(r"T[0-9]+|[(),;]", value))
    tree = {}
    next_internal = -1

    def parse(first):
        nonlocal next_internal
        if first != "(":
            return int(first[1:])
        u = next_internal
        next_internal -= 1
        while True:
            child = parse(next(tokens))
            add_edge(tree, u, child)
            if next(tokens) == ")":
                return u

    parse(next(tokens))
    return tree


def native(binary, out):
    binary = Path(binary).resolve()
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    rng = Random(91531)
    total = 0
    for n in (18, 36, 72):
        for case in range(4):
            trial = out / f"taxa-{n}-case-{case}"
            trial.mkdir()
            edges = random_tree(n, rng, "path" if case % 2 else "random")
            matrix = additive([(a, b, rng.uniform(1.0, 2.0)) for a, b in edges], n)
            taxa = set(range(n))
            expected = splits(topology(edges), taxa)
            _, _, q0 = minimum_spanning_order(matrix)
            groups = list(disjoint_cliques(matrix, 8 * q0, cap=6))
            paths = []
            for i, group in enumerate(groups):
                if len(group) < 4:
                    continue
                subtree, _ = fnj(matrix, group)
                path = trial / f"constraint-{i}.nwk"
                path.write_text(to_newick(subtree, n))
                paths.append(path)
            assert len(paths) >= 2
            distances = trial / "distances.phy"
            distances.write_text(str(n) + "\n" + "\n".join(
                "T" + str(i) + " " + " ".join(f"{v:.10f}" for v in row)
                for i, row in enumerate(matrix)) + "\n")
            result = trial / "result.nwk"
            proc = subprocess.run([binary, "-i", distances, "-o", result, "-q", "fpm",
                                   "-t", *paths], cwd=trial, capture_output=True, text=True,
                                  timeout=20)
            if not result.is_file():
                raise RuntimeError(f"C builder did not return a tree: {proc.stdout}\n{proc.stderr}")
            assert splits(from_newick(result.read_text()), taxa) == expected
            assert splits(reconstruct(matrix, cap=6)[0], taxa) == expected
            total += 1
    print(f"{total} native C constrained-INC comparisons with FNJ constraints")


if __name__ == "__main__":
    native(sys.argv[1], sys.argv[2])
