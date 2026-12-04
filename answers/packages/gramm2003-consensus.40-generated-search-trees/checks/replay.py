"""Check the published star certificate. Optional argument: pinned JSONL.GZ file."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import gzip
import json
import sys

ID = "6_10001001011"
DIGEST = "8c02f903d416c25b3386550d6bdb4629c00ccfbdcddcf3992763225b7de261b1"
BRANCHES = [{0}, {1, 2, 3}, {1, 4, 5}, {2, 3, 4, 5}]


def compare_export(path):
    assert sha256(path.read_bytes()).hexdigest() == DIGEST
    with gzip.open(path, "rt") as rows:
        row = next(r for r in map(json.loads, rows) if r["graph"]["id"] == ID)
    assert row["graph"]["graph_num"] == 30 and row["graph"]["red_vs"] == []
    mask = int(row["graph"]["edges"], 2)
    edges = {(u, v) for v in range(6) for u in range(v) if mask >> (v*(v-1)//2+u) & 1}
    assert edges == {(0, i) for i in range(1, 6)}
    rule = row["rule"]
    assert [set(b["subset"]) for b in rule["subsets"] if b["type"] == "branch"] == BRANCHES
    assert rule["bv"] == [1, 3, 3, 4] and rule["bf_rounded"] == 1.7944
    print("Published export digest, rule, numbering, vector and edge decoding match.")


def replay():
    sets = [{v for v in range(6) if mask >> v & 1} for mask in range(64)]
    triples = [{0, i, j} for i, j in combinations(range(1, 6), 2)]
    covers = [s for s in sets if all(s & triple for triple in triples)]
    assert len(covers) == 38
    assert all(any(b <= s for b in BRANCHES) for s in covers)
    # A branch is a forced partial deletion; it need not hit every path itself.
    beta = Fraction(17944, 10000)
    total = sum(beta**(-len(b)) for b in BRANCHES)
    assert total < 1
    print(f"64 subsets, 38 covers, 10 paths. Local branch sum {total} < 1.")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        compare_export(Path(sys.argv[1]))
    replay()
