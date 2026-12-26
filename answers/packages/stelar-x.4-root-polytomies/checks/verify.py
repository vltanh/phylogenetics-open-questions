#!/usr/bin/env python3
"""Check the exact triplet identity and version-pinned release inference."""

from argparse import ArgumentParser
from itertools import combinations
from math import comb
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from root_polytomy_adapter import choose_sentinel, drop_sentinel, graft, infer_local


def topology(newick):
    """Read the unannotated, alphanumeric-labelled synthetic fixtures."""
    return eval_newick(newick.strip().rstrip(";"))


def eval_newick(node):
    if not node.startswith("("):
        assert re.fullmatch(r"[A-Za-z0-9_]+", node)
        return node
    pieces = []
    start = 1
    depth = 0
    for i in range(1, len(node) - 1):
        token = node[i]
        if token == "(":
            depth += 1
        elif token == ")":
            depth -= 1
        elif token == "," and depth == 0:
            pieces.append(eval_newick(node[start:i]))
            start = i + 1
    pieces.append(eval_newick(node[start:-1]))
    return tuple(pieces)


def paths(tree, prefix=()):
    if isinstance(tree, str):
        return {tree: prefix}
    return {leaf: path for i, child in enumerate(tree)
            for leaf, path in paths(child, prefix + (i,)).items()}


def lca_depth(path, other):
    depth = 0
    for a, b in zip(path, other):
        if a != b:
            break
        depth += 1
    return depth


def resolved(path_map, triple):
    joined = [(lca_depth(path_map[a], path_map[b]), (a, b)) for a, b in combinations(triple, 2)]
    deepest, pair = max(joined)
    return pair if sum(depth == deepest for depth, _ in joined) == 1 else None


def score(genes, candidate):
    species = paths(candidate)
    counts = 0
    for tree in genes:
        gene = paths(tree)
        for triple in combinations(sorted(gene.keys() & species.keys()), 3):
            pair = resolved(gene, triple)
            counts += pair is not None and pair == resolved(species, triple)
    return counts


def release_run(executable, directory, args, expect_failure=False):
    out = subprocess.run([executable, *args, "--cpu", "--threads", "2"], cwd=directory,
                         text=True, capture_output=True, check=False)
    log = out.stdout + out.stderr
    if expect_failure:
        assert out.returncode, log
    else:
        assert not out.returncode, log
    return log


def reported_score(log):
    result = re.findall(r"Triplet score\s+(\d+)", log)
    assert len(result) == 1, log
    return int(result[0])


def run(executable, scratch):
    genes = ["((A,B),C,D);", "(A,(B,D),E);", "((A,E),(B,C));", "(B,C,D,E);"]
    candidates = ["(((A,B),C),(D,E));", "((A,E),(B,(C,D)));", "(A,(B,(C,(D,E))));"]
    sentinel = choose_sentinel(genes + candidates)
    padded = [graft(tree, sentinel) for tree in genes]
    assert choose_sentinel(["(STELAR_X_ARTIFICIAL_OUTGROUP_0,A,B);"]) == (
        "STELAR_X_ARTIFICIAL_OUTGROUP_1"
    )
    offset = sum(comb(len(paths(topology(gene))), 2) for gene in genes)
    before = [score(list(map(topology, genes)), topology(tree)) for tree in candidates]
    lifted = [graft(tree, sentinel) for tree in candidates]
    assert [score(list(map(topology, padded)), topology(tree)) for tree in lifted] == [
        original + offset for original in before
    ]

    if executable is None:
        print(f"PASS: exact triplet-score identity with offset {offset} and scores {before}")
        return

    with TemporaryDirectory(dir=scratch) as name:
        directory = Path(name)
        bad = directory / "root-polytomy.tre"
        bad.write_text("(A,B,C);\n")
        candidate = directory / "candidate.tre"
        candidate.write_text("((A,C),B);\n")
        failure = release_run(executable, directory, ["-i", str(bad), "-c", str(candidate),
                                                       "--keep-polytomy-during-inference"],
                              expect_failure=True)
        assert "top-level node has 3 children" in failure

        inputs = directory / "padded.tre"
        inputs.write_text("\n".join(padded) + "\n")
        for original, tree in zip(before, lifted):
            candidate.write_text(tree + "\n")
            for kernel in ("I1", "I2", "I3", "I4"):
                log = release_run(executable, directory, ["-i", str(inputs), "-c", str(candidate),
                                                         "--intersection-method", kernel])
                assert reported_score(log) == original + offset

        original = ["(A,B,C);"] * 4 + ["((A,C),B);"]
        output, log = infer_local(executable, original, directory, 2)
        assert resolved(paths(topology(output)), ("A", "B", "C")) == ("A", "C")
        assert reported_score(log) == 19  # Extra offset of three from the administrative star.
        tag = choose_sentinel(original)
        inputs.write_text("\n".join(graft(tree, tag) for tree in original) + "\n")
        unaugmented_outgroup = directory / "native-keep.tre"
        native_log = release_run(executable, directory, ["-i", str(inputs), "-o",
                                 str(unaugmented_outgroup), "--search-space", "S1",
                                 "--keep-polytomy-during-inference"])
        assert reported_score(native_log) == 16
        assert resolved(paths(topology(drop_sentinel(unaugmented_outgroup.read_text(), tag))),
                        ("A", "B", "C")) == ("A", "C")
        default = directory / "default.tre"
        default_log = release_run(executable, directory, ["-i", str(inputs), "-o", str(default),
                                                         "--search-space", "S1"])
        assert reported_score(default_log) == 15
        assert resolved(paths(topology(drop_sentinel(default.read_text(), tag))),
                        ("A", "B", "C")) == ("A", "B")

        # Neither observed gene covers the full taxon set. The administrative
        # star supplies the sole new root split and old X remains unresolved.
        incomplete = ["((A,B),C);", "(B,C,D);"]
        output, fallback_log = infer_local(executable, incomplete, directory, 2)
        assert set(topology(output)) == {"A", "B", "C", "D"}, output
        assert reported_score(fallback_log) == 12
        # A fully unresolved old root stays unresolved after the wrapper.
        star_out, star_log = infer_local(executable, ["(A,B,C);"], directory, 2)
        assert set(topology(star_out)) == {"A", "B", "C"}, star_out
        assert reported_score(star_log) == 6
        annotated = ["(('A,a':1,'B b':1):2,'O''Neil':2,C:3)Root:4;"]
        quoted_out, quoted_log = infer_local(executable, annotated, directory, 2)
        for name in ("'A,a'", "'B b'", "'O''Neil'", "C"):
            assert name in quoted_out, quoted_out
        assert reported_score(quoted_log) == 12

    print(f"PASS: 12 native fixed-tree checks on I1–I4, score offset {offset}")
    print("PASS: native root rejection, native opt-in AC versus default AB, and exact adapter")
    print("PASS: S1 unresolved-star fallback with no complete observed locus")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--stelarx", type=Path)
    args = parser.parse_args()
    work = Path.home() / ".local/state/agent-scratch/stelar-root-adapter"
    work.mkdir(parents=True, exist_ok=True)
    run(str(args.stelarx.resolve()) if args.stelarx else None, work)
