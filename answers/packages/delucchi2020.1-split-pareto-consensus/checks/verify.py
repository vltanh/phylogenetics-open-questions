#!/usr/bin/env python3
"""Independent exhaustive topology, split, batching and boundary audit. No Lean call."""
from functools import lru_cache
from itertools import product
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("split_consensus", ROOT / "consensus.py")
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)


@lru_cache(None)
def partitions(mask):
    if not mask:
        return ((),)
    x, result = mask & -mask, []
    for p in partitions(mask ^ x):
        result.append((x,) + p)
        for j in range(len(p)):
            result.append(p[:j] + (p[j] | x,) + p[j + 1:])
    return tuple(result)


@lru_cache(None)
def rooted_trees(mask):
    """Independent literal tree enumeration by root-child set partitions."""
    if mask & (mask - 1) == 0:
        return (mask,)
    out = []
    for p in partitions(mask):
        if len(p) >= 2:
            out.extend(product(*(rooted_trees(b) for b in p)))
    return tuple(out)


def clusters(tree):
    if isinstance(tree, int):
        return frozenset((tree,))
    children = [clusters(c) for c in tree]
    full = 0
    for child in children:
        full |= max(child, key=int.bit_count)
    return frozenset((full,)).union(*children)


def family_bits(h):
    return sum(1 << c for c in h)


def cut_bits(h, n):
    full = (1 << n) - 1
    return family_bits(h | {full ^ c for c in h})


def rename(h, perm):
    return frozenset(sum(1 << perm[i] for i in range(len(perm)) if c >> i & 1) for c in h)


def restrict(h, mask):
    return frozenset(c & mask for c in h if c & mask)


def main():
    reports = []
    for n in range(1, 6):
        full = (1 << n) - 1
        trees = rooted_trees(full)
        hs = [clusters(t) for t in trees]
        ids = {h: i for i, h in enumerate(hs)}
        assert len(ids) == len(hs)
        size = len(hs)
        bits = [family_bits(h) for h in hs]
        cuts = [cut_bits(h, n) for h in hs]
        small = sum(1 << c for c in range(full + 1) if 2 * c.bit_count() <= n)
        table = [[0] * size for _ in range(size)]
        for i, h in enumerate(hs):
            for j, k in enumerate(hs):
                out = module.consensus_masks([h, k], n)
                module.validate_hierarchy(out, n)
                assert out in ids and h & k <= out <= h | k
                assert cut_bits(out, n) == cuts[i] & cuts[j]
                direct = bits[i] & bits[j] | small & (bits[i] | bits[j]) & cuts[i] & cuts[j]
                assert family_bits(out) == direct
                table[i][j] = ids[out]
        for i in range(size):
            assert table[i][i] == i
            for j in range(size):
                assert table[i][j] == table[j][i]
                ij = table[i][j]
                for k in range(size):
                    value = table[ij][k]
                    assert value == table[i][table[j][k]]
                    direct = bits[i] & bits[j] & bits[k] | small & (bits[i] | bits[j] | bits[k]) & cuts[i] & cuts[j] & cuts[k]
                    assert bits[value] == direct
        neutrality = 0
        if n >= 2:
            for perm in (tuple(range(1, n)) + (0,), (1, 0) + tuple(range(2, n))):
                image = [ids[rename(h, perm)] for h in hs]
                for i in range(size):
                    for j in range(size):
                        assert image[table[i][j]] == table[image[i]][image[j]]
                        neutrality += 1
        monotone = 0
        for i, h in enumerate(hs):
            for j, k in enumerate(hs):
                if h <= k:
                    for z in range(size):
                        assert hs[table[i][z]] <= hs[table[j][z]]
                        monotone += 1
        reports.append({"taxa": n, "rooted_trees": size, "ordered_pairs": size * size,
                        "triples_and_direct_batching": size ** 3,
                        "generator_neutrality_checks": neutrality,
                        "refinement_checks": monotone})
        print(reports[-1], flush=True)
    left = module.parse_newick("((a,b),c,d);")
    root_example = module.consensus_newick(["((a,b),c,d);", "(a,b,(c,d));"])
    assert root_example["newick"] == "((a,b),(c,d));"
    triple_example = module.consensus_newick(["((a,b),c,d);", "((a,b,d),c);"])
    assert triple_example["newick"] == "(a,b,c,d);"
    p5 = [frozenset((31, 1, 2, 4, 8, 16, 3)),
          frozenset((31, 1, 2, 4, 8, 16, 19))]
    upper = module.consensus_masks(p5, 5)
    lower = module.consensus_masks([restrict(h, 15) for h in p5], 4)
    assert 3 in lower and 3 not in restrict(upper, 15) and 12 not in restrict(upper, 15)
    assert module.consensus_newick(["a;"])["newick"] == "a;"
    result = {"by_taxon_count": reports,
              "total_pairs": sum(x["ordered_pairs"] for x in reports),
              "total_triples_and_batchings": sum(x["triples_and_direct_batching"] for x in reports),
              "opposite_rootings": root_example,
              "rooted_triple_boundary": triple_example,
              "extension_boundary": "passed using literal nonempty cluster intersections",
              "lean_check": "run separately with lake build"}
    (ROOT / "checks/verification.json").write_text(json.dumps(result, indent=2) + "\n")
    print("PASS; saved checks/verification.json")


if __name__ == "__main__":
    main()
