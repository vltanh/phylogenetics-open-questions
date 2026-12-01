"""A dependency-free implementation of forced-merger Tuffley closure.

Input: JSON {"taxa": [...], "forests": [{"components": [[...], ...],
"splits": [[[...], [...]], ...]}, ...]}. Splits are unordered and include
pendant edges when present. Labels at internal vertices, multiple labels at
one vertex, and singleton components are permitted. The input should contain
all edge splits of each forest. The validator checks the split axioms.

The Python implementation is independently checked, not extracted from Lean.
The Lean theorem proves the algorithm's mathematical specification.
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Forest:
    components: tuple[frozenset, ...]
    splits: tuple[tuple[frozenset, frozenset], ...]

    @classmethod
    def read(cls, data: dict) -> "Forest":
        return cls(tuple(map(frozenset, data["components"])),
                   tuple((frozenset(a), frozenset(b)) for a, b in data["splits"]))

    def validate(self, taxa: frozenset) -> None:
        assert all(self.components), "Empty component"
        assert frozenset().union(*self.components) == taxa, "Taxa mismatch"
        assert sum(map(len, self.components)) == len(taxa), "Overlapping components"
        for a, b in self.splits:
            assert a and b and a.isdisjoint(b), "Invalid split"
            assert a | b in self.components, "Split does not cover one component"
        for a, b in self.splits:
            for c, d in self.splits:
                if a | b == c | d:
                    assert any(not x & y for x, y in ((a, c), (a, d), (b, c), (b, d))), \
                        "Incompatible edge splits"

    def same_component(self, a: frozenset, b: frozenset) -> bool:
        return any(a | b <= c for c in self.components)

    def separates(self, a: frozenset, b: frozenset) -> bool:
        return any((a <= x and b <= y) or (a <= y and b <= x)
                   for x, y in self.splits)


def solve(taxa: list, forests: list[Forest], reverse: bool = False) -> dict:
    """Return a finest common lower partition, or a forced-merge obstruction.

    One merge per round; order may be reversed to check schedule independence.
    A round scans pairs of current blocks against every input forest. On a
    successful run this is the asynchronous closure formalized in Lean.
    """
    universe = frozenset(taxa)
    if len(universe) != len(taxa):
        raise ValueError("Repeated taxon")
    for f in forests:
        f.validate(universe)
    blocks = [frozenset([x]) for x in taxa]
    trace = []
    while True:
        # A previous forced merge may have crossed a source component boundary.
        for i, f in enumerate(forests):
            for block in blocks:
                if not any(block <= c for c in f.components):
                    pair = next((x, y) for x in block for y in block
                                if not any({x, y} <= c for c in f.components))
                    return {"exists": False, "obstruction_forest": i,
                            "obstruction_pair": list(pair), "merges": trace}
        candidates = [(a, b) for a in range(len(blocks)) for b in range(a + 1, len(blocks))]
        if reverse:
            candidates.reverse()
        found = None
        for a, b in candidates:
            for i, f in enumerate(forests):
                if f.same_component(blocks[a], blocks[b]) and not f.separates(blocks[a], blocks[b]):
                    found = (a, b, i)
                    break
            if found is not None:
                break
        if found is None:
            return {"exists": True, "partition": [sorted(b, key=repr) for b in blocks],
                    "merges": trace}
        a, b, i = found
        trace.append({"forest": i, "left": sorted(blocks[a], key=repr),
                      "right": sorted(blocks[b], key=repr)})
        blocks[a] |= blocks[b]
        del blocks[b]


def verify_certificate(taxa: list, forests: list[Forest], result: dict) -> bool:
    """Replay each forced merge; check a positive witness or a rejecting pair."""
    blocks = {frozenset([x]) for x in taxa}
    for merge in result["merges"]:
        a, b = frozenset(merge["left"]), frozenset(merge["right"])
        if a == b or a not in blocks or b not in blocks:
            return False
        f = forests[merge["forest"]]
        if not f.same_component(a, b) or f.separates(a, b):
            return False
        blocks.remove(a)
        blocks.remove(b)
        blocks.add(a | b)
    if result["exists"]:
        if blocks != {frozenset(b) for b in result["partition"]}:
            return False
        return all(all(any(b <= c for c in f.components) for b in blocks)
                   and all(not f.same_component(a, b) or f.separates(a, b)
                           for a in blocks for b in blocks if a != b)
                   for f in forests)
    x, y = result["obstruction_pair"]
    f = forests[result["obstruction_forest"]]
    return any({x, y} <= b for b in blocks) and not any({x, y} <= c for c in f.components)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    networks = [Forest.read(f) for f in data["forests"]]
    answer = solve(data["taxa"], networks)
    assert verify_certificate(data["taxa"], networks, answer)
    print(json.dumps(answer, indent=2))
