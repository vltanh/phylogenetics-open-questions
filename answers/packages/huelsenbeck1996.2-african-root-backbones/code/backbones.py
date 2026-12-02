"""Emit partial Newick trees for a fixed-outgroup MRCA depth threshold."""

from argparse import ArgumentParser
from collections.abc import Iterator, Sequence
from itertools import permutations
import re


def backbone_newicks(
    outgroup: str,
    target: Sequence[str],
    other: Sequence[str],
    depth: int,
) -> Iterator[tuple[tuple[str, ...], str | None]]:
    """Yield ordered witnesses and their Newick backbones.

    A None backbone has no nontrivial split and calls for unrestricted search.
    An empty iterator describes an infeasible threshold.
    """
    if not target or len(target) + len(other) < 2:
        raise ValueError("use at least two ingroup tips and a nonempty target set")
    if depth < 0:
        raise ValueError("depth must be nonnegative")
    labels = (outgroup, *target, *other)
    if len(set(labels)) != len(labels):
        raise ValueError("all tip labels must be distinct")
    if any(not re.fullmatch(r"[a-zA-Z0-9_.-]+", label) for label in labels):
        raise ValueError("use alphanumerics, period, underscore or hyphen in labels")

    if depth > len(other):
        return

    target_tree = target[0] if len(target) == 1 else "(" + ",".join(target) + ")"
    for witnesses in permutations(other, depth):
        if depth == 0 or (depth == 1 and len(target) == 1):
            yield witnesses, None
            continue
        # Emit one string with d groups. Its outermost node holds the outgroup.
        prefix = "".join(f"({label}," for label in witnesses[1:])
        suffix = ")" * depth
        yield witnesses, f"({outgroup},{witnesses[0]},{prefix}{target_tree}{suffix};"


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--outgroup", required=True)
    parser.add_argument("--target", nargs="+", required=True)
    parser.add_argument("--other", nargs="*", default=[])
    parser.add_argument("--depth", type=int, required=True)
    args = parser.parse_args()
    try:
        emitted = False
        for _, tree in backbone_newicks(args.outgroup, args.target, args.other, args.depth):
            print(tree if tree is not None else "UNCONSTRAINED")
            emitted = True
        if not emitted:
            print("INFEASIBLE")
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
