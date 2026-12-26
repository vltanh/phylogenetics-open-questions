"""Exhaustive small-topology checks for the depth and split characterizations."""

from argparse import ArgumentParser
from functools import cache
from itertools import combinations, permutations
from math import perm
from pathlib import Path
import random
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from backbones import backbone_newicks


def all_subsets(labels):
    for size in range(len(labels) + 1):
        yield from combinations(labels, size)


@cache
def trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    first, *rest = labels
    result = []
    for chosen in all_subsets(rest):
        left_labels = (first, *chosen)
        right_labels = tuple(label for label in labels if label not in left_labels)
        if right_labels:
            result.extend((l, r) for l in trees(left_labels) for r in trees(right_labels))
    return tuple(result)


@cache
def leafset(tree):
    if isinstance(tree, str):
        return frozenset((tree,))
    return leafset(tree[0]) | leafset(tree[1])


def mrca_depth(tree, target):
    depth = 0
    while not isinstance(tree, str):
        for child in tree:
            if target <= leafset(child):
                tree = child
                depth += 1
                break
        else:
            break
    return depth


def penny_pattern(tree, target):
    for first, second in (tree, tree[::-1]):
        if leafset(first).isdisjoint(target) and not isinstance(second, str):
            if any(leafset(child).isdisjoint(target) for child in second):
                return True
    return False


def restrict(tree, keep):
    if isinstance(tree, str):
        return tree if tree in keep else None
    left, right = (restrict(child, keep) for child in tree)
    if left is None:
        return right
    if right is None:
        return left
    return (left, right)


def displays_spine(tree, witnesses, target):
    for label in witnesses:
        if isinstance(tree, str):
            return False
        left, right = tree
        if left == label:
            tree = right
        elif right == label:
            tree = left
        else:
            return False
    return leafset(tree) == target


def clusters(tree):
    result = {leafset(tree)}
    if not isinstance(tree, str):
        for child in tree:
            result |= clusters(child)
    return result


def parse_unrooted(text):
    """Read emitted safe-label Newick into an unordered split set."""
    tokens = iter(re.findall(r"[^(),;]+|[(),;]", text))
    sides = []

    def group(token):
        if token != "(":
            return frozenset((token,))
        child = group(next(tokens))
        parts = [child]
        token = next(tokens)
        while token == ",":
            parts.append(group(next(tokens)))
            token = next(tokens)
        assert token == ")"
        sides.extend(parts)
        return frozenset.union(*parts)

    labels = group(next(tokens))
    assert next(tokens) == ";"
    assert next(tokens, None) is None
    return labels, {
        frozenset((side, labels - side))
        for side in sides
        if 1 < len(side) < len(labels) - 1
    }


def verify_small_topologies():
    topology_count = 0
    threshold_count = 0
    split_count = 0
    outgroup = "o"
    for n in range(2, 7):
        labels = tuple(f"t{k}" for k in range(n))
        topologies = trees(labels)
        topology_count += len(topologies)
        for target_labels in all_subsets(labels):
            if not target_labels:
                continue
            target = frozenset(target_labels)
            other = tuple(a for a in labels if a not in target)
            for tree in topologies:
                assert penny_pattern(tree, target) == (mrca_depth(tree, target) >= 2)
            for depth in range(len(other) + 2):
                compiled = list(backbone_newicks(outgroup, target_labels, other, depth))
                assert len(compiled) == perm(len(other), depth)
                assert tuple(w for w, _ in compiled) == tuple(permutations(other, depth))
                descriptors = []
                for witnesses, text in compiled:
                    keep = target | frozenset(witnesses)
                    all_labels = keep | {outgroup}
                    if text is None:
                        required = set()
                    else:
                        reported, required = parse_unrooted(text)
                        assert reported == all_labels
                    descriptors.append((witnesses, keep, all_labels, required))
                for tree in topologies:
                    feasible = False
                    by_depth = mrca_depth(tree, target) >= depth
                    threshold_count += 1
                    for witnesses, keep, all_labels, required in descriptors:
                        induced = restrict(tree, keep)
                        splits = {
                            frozenset((cluster, all_labels - cluster))
                            for cluster in clusters(induced)
                        }
                        by_spine = displays_spine(induced, witnesses, target)
                        assert by_spine == required.issubset(splits)
                        feasible |= by_spine
                        split_count += 1
                    assert feasible == by_depth
    four = trees(("t0", "t1", "t2", "t3"))
    target = frozenset(("t2", "t3"))
    assert len(four) == 15
    assert sum(mrca_depth(tree, target) >= 2 for tree in four) == 2
    print(
        f"Checked {topology_count} labelled rooted binary topologies, "
        f"{threshold_count} target and depth tests, and {split_count} split comparisons."
    )


def verify_iqtree(iqtree):
    outgroup = "out_group"
    labels = (outgroup, "a-1", "b.2", "c", "x", "y", "z")
    rng = random.Random(417)
    cases = ((("x", "y", "z"), ("a-1", "b.2", "c")),
             (("x",), ("a-1", "b.2", "c", "y", "z")))
    with TemporaryDirectory(prefix="depth-backbones-") as scratch:
        root = Path(scratch)
        alignment = root / "smoke.fasta"
        alignment.write_text("".join(
            ">" + label + "\n" + "".join(rng.choices("ACGT", k=150)) + "\n"
            for label in labels
        ))
        for case, (target, other) in enumerate(cases):
            _, backbone = next(backbone_newicks(outgroup, target, other, 2))
            constraint = root / f"case{case}.newick"
            constraint.write_text(backbone + "\n")
            prefix = root / f"case{case}"
            subprocess.run(
                [str(iqtree), "-s", str(alignment), "-m", "JC", "-g", str(constraint),
                 "-o", outgroup, "-T", "1", "-seed", "417", "--prefix", str(prefix)],
                check=True, capture_output=True, text=True,
            )
            reported = prefix.with_suffix(".treefile").read_text().strip()
            _, actual = parse_unrooted(re.sub(r":[-+e.0-9]+", "", reported))
            constraint_labels, required = parse_unrooted(backbone)
            induced = {frozenset(side & constraint_labels for side in split) for split in actual}
            assert required <= induced
    print("IQ-TREE honored a partial multifurcating backbone and a partial singleton-target backbone.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--iqtree", type=Path, help="also smoke-test this IQ-TREE executable")
    args = parser.parse_args()
    verify_small_topologies()
    if args.iqtree:
        verify_iqtree(args.iqtree.resolve())
