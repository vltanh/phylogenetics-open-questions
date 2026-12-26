#!/usr/bin/env python3
"""Measure missing-split increments on fragments held out of the example tree."""
from pathlib import Path
import argparse
from decimal import Decimal
import gzip
import hashlib
import json
import random
import re
import tempfile

import dendropy
from paired import run


def input_data(data):
    pins = json.loads(Path(__file__).with_name("observations.json").read_text())
    for name, digest in pins["example_input_sha256"].items():
        assert hashlib.sha256((data / name).read_bytes()).hexdigest() == digest
    raw = gzip.decompress((data / "ref10000.fa.gz").read_bytes()).decode()
    seqs = {}
    for text in raw.split(">")[1:]:
        label, *lines = text.splitlines()
        assert label not in seqs
        seqs[label] = "".join(lines)
    rng = random.Random(73419)
    order = sorted(seqs)
    rng.shuffle(order)
    fragments = {}
    for label in order[:64]:
        s = seqs[label]
        sites = [i for i, base in enumerate(s) if base != "-"]
        k = rng.randrange(len(sites) - 149)
        lo, hi = sites[k], sites[k + 149] + 1
        fragments[label] = "-" * lo + s[lo:hi] + "-" * (len(s) - hi)
    return seqs, fragments, order[64:]


def read_tree(filename):
    return dendropy.Tree.get(path=str(filename), schema="newick", rooting="force-unrooted")


def restricted(data, names):
    t = read_tree(data / "ref10000.fasttree.tre")
    for edge in t.postorder_edge_iter():
        if edge.length is not None:
            edge.length = Decimal(str(edge.length))
    t.retain_taxa_with_labels(names)
    t.suppress_unifurcations()
    if t.seed_node.num_child_nodes() == 2:
        t.deroot()
    assert t.seed_node.num_child_nodes() == 3
    assert {x.taxon.label for x in t.leaf_node_iter()} == set(names)
    return t.as_string(schema="newick", suppress_rooting=True, suppress_internal_node_labels=True)


def measure(args, n, seqs, queries, names, work):
    ref, tree, q = (work / k for k in ("ref.fa", "tree.nwk", "query.fa"))
    ref.write_text("".join(f">{k}\n{seqs[k]}\n" for k in names))
    q.write_text("".join(f">{k}\n{v}\n" for k, v in queries.items()))
    tree.write_text(restricted(args.data, names))
    result = {}
    for key, binary in (("stock", args.stock), ("stride", args.stride)):
        rows, numbered = run(binary.resolve(), ref, tree, q, args.data / "aln_dna.fa.raxml.bestModel",
                             threads=3)
        assert set(rows) == set(queries)
        assert numbered == result.setdefault("tree", numbered)
        result[key] = rows
        print(n, key, "finished", flush=True)
    return result


def sides(tree, order):
    """Orient every split away from the first backbone leaf."""
    bits = {label: 1 << i for i, label in enumerate(order)}
    mask = (1 << len(order)) - 1
    by_edge = {}
    for u in tree.postorder_node_iter():
        if u.is_leaf():
            u.desc = bits.get(u.taxon.label, 0)
        else:
            u.desc = sum(v.desc for v in u.child_node_iter())
        side = u.desc ^ mask if u.desc & 1 else u.desc
        if side:
            by_edge[u.edge] = side
    assert tree.seed_node.desc == mask
    return by_edge


def increment(truth, estimated, s, t):
    """Increase in missing splits for two oriented insertion sides."""
    assert s in truth and t in estimated
    return int(s != t) + sum(((a & s) == s) != ((a & t) == t)
                             for a in (truth & estimated) - {s, t})


def delta(data, result, names, queries):
    n = len(names)
    mask = (1 << n) - 1
    numbered = re.sub(r":[^{}:(),]+\{(\d+)\}", r":\1", result["tree"])
    observed = dendropy.Tree.get(data=numbered, schema="newick", rooting="force-unrooted")
    edges = {int(e.length): side for e, side in sides(observed, names).items()}
    base = set(edges.values())
    assert len(base) == len(edges) == 2 * n - 3
    assert base == set(sides(read_tree(data / "ref10000.fasttree.tre"), names).values())
    ref = set(sides(read_tree(data / "ref10000.tre"), names + list(queries)).values())
    before = {a & mask for a in ref} - {0}
    assert len(before) == len(base)
    missing = len(before - base)
    out = {}
    distances = []
    for i, query in enumerate(queries):
        q = 1 << (n + i)
        after = {a & (mask | q) for a in ref} - {0}
        assert len(after) == 2 * (n + 1) - 3
        true_side, = (a for a in before if a in after and a | q in after)
        assert after == {a | q if a & true_side == true_side else a for a in before} | {q, true_side}
        out[query] = {}
        for build in ("stock", "stride"):
            edge = result[build][query]["edge"]
            s = edges[edge]
            placed = {a | q if s & a == s else a for a in base} | {q, s}
            assert len(placed) == len(after)
            diff = len(after - placed) - missing
            assert diff == increment(before, base, true_side, s)
            out[query][build] = dict(edge=edge, delta=diff)
        original, revised = (edges[result[b][query]["edge"]] for b in ("stock", "stride"))
        distance = increment(base, base, original, revised)
        assert abs(out[query]["stock"]["delta"] - out[query]["stride"]["delta"]) <= distance
        distances.append(distance)
    print(n, "sum and maximum of split distances", sum(distances), max(distances), flush=True)
    return dict(backbone_fn=missing, queries=out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("stock", "stride", "data", "output"):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    seqs, queries, pool = input_data(args.data)
    args.output.mkdir()
    saved = json.loads(Path(__file__).with_name("heldout.json").read_text())
    for n in (2000, 2001, 5000):
        with tempfile.TemporaryDirectory() as work:
            result = measure(args, n, seqs, queries, pool[:n], Path(work))
        scores = delta(args.data, result, pool[:n], queries)
        assert saved[str(n)] == scores
        with (args.output / f"delta{n}.json").open("x") as f:
            json.dump(scores, f, indent=2, sort_keys=True)
            f.write("\n")
        with (args.output / f"{n}.json").open("x") as f:
            json.dump(result, f, indent=2, sort_keys=True)
            f.write("\n")
