"""Recover a representative from complete quartet supports or counts in JSON."""
import argparse
import json
from math import isqrt
from pathlib import Path

from blob import PAIRINGS, quartet_bit, recover
from planar import infer


def classify(counts, threshold=None):
    """Estimate displayed support using count differences from the row minimum."""
    if not counts or any(len(v) != 3 or any(type(x) is not int or x < 0 for x in v)
                         for v in counts.values()):
        raise ValueError("each count row needs three nonnegative integers")
    m = sum(next(iter(counts.values())))
    if m == 0 or any(sum(v) != m for v in counts.values()):
        raise ValueError("counts need a common positive locus total")
    if threshold is None:
        scale = m * m.bit_length()
        threshold = isqrt(scale)
        threshold += int(threshold**2 < scale)
    if type(threshold) is not int or threshold < 0:
        raise ValueError("threshold must be a nonnegative integer")
    return {q: sum(1 << i for i,c in enumerate(v) if c > min(v) + threshold)
            for q,v in counts.items()}, threshold


def parse(raw, threshold=None):
    taxa = raw["taxa"]
    if not isinstance(taxa,list) or len(taxa) < 4 or len(set(taxa)) != len(taxa) or not (
        all(type(t) is str for t in taxa) or all(type(t) is int for t in taxa)
    ):
        raise ValueError("provide distinct string or integer taxon labels")
    measured = "counts" in raw
    if measured == ("quartets" in raw):
        raise ValueError("specify either counts or quartets")
    if not measured and threshold is not None:
        raise ValueError("threshold applies only to count data")
    allowed = set(taxa)
    table = {}
    for q, data in raw["counts" if measured else "quartets"]:
        if (not isinstance(q,list) or len(q) != 4 or len(set(q)) != 4
                or any(type(t) is not type(taxa[0]) or t not in allowed for t in q)):
            raise ValueError("each quartet needs four distinct known labels")
        key = tuple(sorted(q))
        if key in table:
            raise ValueError("repeated quartet")
        if not isinstance(data,list):
            raise ValueError("each quartet needs a list of counts or split codes")
        index = [quartet_bit(q[a],q[b],q[c],q[d]) for (a,b),(c,d) in PAIRINGS]
        if measured:
            if len(data) != 3:
                raise ValueError("provide a count per split")
            table[key] = tuple(data[index.index(bit)] for bit in (1,2,4))
        else:
            if (any(type(i) is not int or i not in (0,1,2) for i in data)
                    or len(set(data)) != len(data)):
                raise ValueError("split codes must be distinct integers in 0, 1, 2")
            table[key] = sum(index[i] for i in data)
    if measured:
        table,threshold = classify(table,threshold)
    return taxa,table,threshold


def solve(raw, level=None, threshold=None):
    taxa,table,threshold = parse(raw,threshold)
    if level is not None and level not in (1,2):
        raise ValueError("the prescribed level must be 1 or 2")
    solution = infer(taxa,table) if level is None else recover(taxa,table,level)
    order = solution.order
    answer = {"order": order, "hybrid_leaves": [order[i] for i in solution.hybrids]}
    if level is None:
        edges,arcs = solution.dual()
        answer.update(faces=solution.faces, edges=edges, hybrid_arcs=arcs)
    else:
        answer["chord_gaps"] = [[order[i-1],order[i]] for i in solution.chord]
    if threshold is not None:
        answer["threshold"] = threshold
    return answer


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("quartets", type=Path)
    cli.add_argument("--level", type=int, choices=(1,2),
                     help="search only the specified cycle or theta class")
    cli.add_argument("--threshold", type=int,
                     help="count margin above the minimum, default ceil(sqrt(m * bit_length(m)))")
    args = cli.parse_args()
    try:
        result = solve(json.loads(args.quartets.read_text()), args.level, args.threshold)
    except (ValueError, KeyError, TypeError, OSError) as error:
        cli.error(str(error))
    print(json.dumps(result))


if __name__ == "__main__":
    main()
